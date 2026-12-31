import CrossedStars.Statement
import StrongLinks.Count
import SevenAndThree.Shapes

/-!
# The 25 rays are different (056bp47, start of section 1)

READ THIS.  `normal`: two rays have at most one common normal; `name_injective`, `old_card`: 25 different rays; `not_across`: no right angle between a centre `X`, `Y` and a centre `C`, `D`; `leaf_hub`,
`leaf_other`: a leaf is at a right angle to neither `H` nor the other centre of its pair (its base would be one of the first two).
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace CrossedStars

variable {V : Type} {x : V → E} {e : Fin 12 → Fin 3 → V}

/-- **Two rays have one common normal.** -/
theorem normal (hx : RealRays x) {p q u v : V} (pq : p ≠ q) (pu : ⟪x p, x u⟫_ℝ = 0) (qu : ⟪x q, x u⟫_ℝ = 0) (pv : ⟪x p, x v⟫_ℝ = 0) (qv : ⟪x q, x v⟫_ℝ = 0) : u = v := by
  by_contra uv
  have sw : ∀ {i j}, ⟪x i, x j⟫_ℝ = 0 → ⟪x j, x i⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  obtain ⟨r, h⟩ := ThirtyContacts.parallel (ThirtyContacts.indep hx.1 hx.2 pq) (hx.1 u) (sw pv) (sw qv) (sw pu) (sw qu)
  exact hx.2 u v uv r h

/-- Two different bases have at most one common ray. -/
theorem two_common {n : ℕ} {e : Fin n → Fin 3 → V} (h : Bases x e) {i j : Fin n} {a a' b b' : Fin 3} (aa : a ≠ a') (h1 : e i a = e j b) (h2 : e i a' = e j b') : i = j := by
  refine h.different ?_
  have bb : b ≠ b' := fun k => aa (h.inj i (by rw [h1, h2, k]))
  have third : ∀ a a' : Fin 3, a ≠ a' → ∃ c, c ≠ a ∧ c ≠ a' ∧ ∀ d, d = a ∨ d = a' ∨ d = c := by decide
  obtain ⟨c, ca, ca', all⟩ := third a a' aa
  obtain ⟨c', cb, cb', all'⟩ := third b b' bb
  have k : e i c = e j c' := normal h.rays (p := e i a) (q := e i a') (fun k => aa (h.inj i k)) (h.base i a c ca.symm) (h.base i a' c ca'.symm)
    (by rw [h1]; exact h.base j b c' cb.symm) (by rw [h2]; exact h.base j b' c' cb'.symm)
  ext v
  simp only [StrongLinks.setOf, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨d, rfl⟩; rcases all d with rfl | rfl | rfl
    exacts [⟨b, h1.symm⟩, ⟨b', h2.symm⟩, ⟨c', k.symm⟩]
  · rintro ⟨d, rfl⟩; rcases all' d with rfl | rfl | rfl
    exacts [⟨a, h1⟩, ⟨a', h2⟩, ⟨c, k⟩]

/-- The other centre of the pair. -/
def opp : Fin 4 → Fin 4 := ![1, 0, 3, 2]
/-- The base of a centre: 0 for `X`, `Y`, 1 for `C`, `D`; and the place in it. -/
def home : Fin 4 → Fin 12 := ![0, 0, 1, 1]
def spot : Fin 4 → Fin 3 := ![1, 2, 1, 2]

theorem centre_eq (e : Fin 12 → Fin 3 → V) (k : Fin 4) : centre e k = e (home k) (spot k) := by fin_cases k <;> rfl

variable (h : Crossed x e)
include h

theorem Crossed.hub_home (k : Fin 4) : e (home k) 0 = e 0 0 := by
  have := h.hub
  fin_cases k <;> [rfl; rfl; exact this; exact this]

theorem Crossed.hub_centre (k : Fin 4) : ⟪x (e 0 0), x (centre e k)⟫_ℝ = 0 := by
  rw [centre_eq, ← h.hub_home k]; exact h.bases.base _ _ _ (by fin_cases k <;> decide)

theorem Crossed.centre_opp (k : Fin 4) : ⟪x (centre e k), x (centre e (opp k))⟫_ℝ = 0 := by
  rw [centre_eq, centre_eq, show home (opp k) = home k by fin_cases k <;> rfl]; exact h.bases.base _ _ _ (by fin_cases k <;> decide)

theorem Crossed.centre_leaf (i : Fin 10) (a : Fin 2) : ⟪x (centre e (star i)), x (leaf e i a)⟫_ℝ = 0 := by
  rw [← h.mid i]; exact h.bases.base _ _ _ (Fin.succ_ne_zero a).symm

theorem Crossed.leaf_leaf (i : Fin 10) {a b : Fin 2} (ab : a ≠ b) : ⟪x (leaf e i a), x (leaf e i b)⟫_ℝ = 0 := h.bases.base _ _ _ fun k => ab (Fin.succ_injective _ k)

theorem Crossed.hub_ne (k : Fin 4) : e 0 0 ≠ centre e k := fun t => by
  rw [centre_eq e k, ← h.hub_home k] at t
  exact absurd (h.bases.inj _ t) (by fin_cases k <;> decide)

theorem Crossed.centre_inj : Function.Injective (centre e) := fun k l t => by
  by_contra kl
  by_cases s : home k = home l
  · rw [centre_eq, centre_eq, s] at t
    have := h.bases.inj _ t
    clear t
    revert k l; decide
  · refine s (two_common h.bases (a := 0) (b := 0) (a' := spot k) (b' := spot l) (by fin_cases k <;> decide) ?_ ?_)
    · rw [h.hub_home, h.hub_home]
    · rw [← centre_eq e k, ← centre_eq e l, t]

/-- **No right angle between the pairs of centres.** -/
theorem Crossed.not_across {k l : Fin 4} (kl : home k ≠ home l) : ⟪x (centre e k), x (centre e l)⟫_ℝ ≠ 0 := fun t => by
  have := h.centre_inj (normal h.bases.rays (h.hub_ne k) (h.hub_centre (opp k)) (h.centre_opp k) (h.hub_centre l) t)
  subst this
  exact kl (by fin_cases k <;> rfl)

omit h in
theorem wing_ne (i : Fin 10) (k : Fin 4) : wing i ≠ home k := by revert i k; decide
omit h in
theorem wing_inj : Function.Injective wing := by decide

theorem Crossed.leaf_ne_hub (i : Fin 10) (a : Fin 2) : leaf e i a ≠ e 0 0 := fun t => by
  refine wing_ne i (star i) (two_common h.bases (a := 0) (b := spot (star i)) (a' := a.succ) (b' := 0) (Fin.succ_ne_zero a).symm ?_ ?_)
  · rw [h.mid, centre_eq]
  · rw [h.hub_home]; exact t

theorem Crossed.leaf_ne_opp (i : Fin 10) (a : Fin 2) : leaf e i a ≠ centre e (opp (star i)) := fun t => by
  refine wing_ne i (star i) (two_common h.bases (a := 0) (b := spot (star i)) (a' := a.succ) (b' := spot (opp (star i))) (Fin.succ_ne_zero a).symm ?_ ?_)
  · rw [h.mid, centre_eq]
  · rw [show home (star i) = home (opp (star i)) by generalize star i = k; fin_cases k <;> rfl, ← centre_eq e]; exact t

/-- **A leaf is not at a right angle to `H`**, -/
theorem Crossed.leaf_hub (i : Fin 10) (a : Fin 2) : ⟪x (e 0 0), x (leaf e i a)⟫_ℝ ≠ 0 := fun t =>
  h.leaf_ne_opp i a (normal h.bases.rays (h.hub_ne (star i)) t (h.centre_leaf i a) (h.hub_centre _) (h.centre_opp _))

/-- **nor to the other centre.** -/
theorem Crossed.leaf_other (i : Fin 10) (a : Fin 2) : ⟪x (centre e (opp (star i))), x (leaf e i a)⟫_ℝ ≠ 0 := fun t => by
  refine h.leaf_ne_hub i a (normal h.bases.rays (p := centre e (star i)) (q := centre e (opp (star i))) (fun k => ?_) (h.centre_leaf i a) t ?_ ?_)
  · have := h.centre_inj k; clear k; revert this; generalize star i = k; revert k; decide
  · rw [real_inner_comm]; exact h.hub_centre _
  · rw [real_inner_comm]; exact h.hub_centre _

theorem Crossed.leaf_ne_centre (i : Fin 10) (a : Fin 2) (k : Fin 4) : leaf e i a ≠ centre e k := fun t => h.leaf_hub i a (by rw [t]; exact h.hub_centre k)

theorem Crossed.leaf_inj {i j : Fin 10} {a b : Fin 2} (t : leaf e i a = leaf e j b) : i = j ∧ a = b := by
  have ij : i = j := by
    by_cases s : star i = star j
    · exact wing_inj (two_common h.bases (a := 0) (b := 0) (a' := a.succ) (b' := b.succ) (Fin.succ_ne_zero a).symm (by rw [h.mid, h.mid, s]) t)
    · refine absurd (normal h.bases.rays (fun k => s (h.centre_inj k)) (h.centre_leaf i a) (by rw [t]; exact h.centre_leaf j b) ?_ ?_) (h.leaf_ne_hub i a) <;>
      · rw [real_inner_comm]; exact h.hub_centre _
  subst ij
  exact ⟨rfl, Fin.succ_injective _ (h.bases.inj _ t)⟩

/-- **The 25 names are different rays.** -/
theorem Crossed.name_injective : Function.Injective (name e) := by
  have five : Function.Injective (Fin.cons (e 0 0) (centre e) : Fin 5 → V) := Fin.cons_injective_iff.2 ⟨fun ⟨k, hk⟩ => h.hub_ne k hk.symm, h.centre_inj⟩
  rintro (i | ⟨i, a⟩) (j | ⟨j, b⟩) t
  · exact congrArg _ (five t)
  · exfalso
    revert t; refine Fin.cases (fun t => ?_) (fun k t => ?_) i
    exacts [h.leaf_ne_hub j b t.symm, h.leaf_ne_centre j b k t.symm]
  · exfalso
    revert t; refine Fin.cases (fun t => ?_) (fun k t => ?_) j
    exacts [h.leaf_ne_hub i a t, h.leaf_ne_centre i a k t]
  · obtain ⟨rfl, rfl⟩ := h.leaf_inj t; rfl

/-- The names are all rays of the twelve bases. -/
theorem Crossed.old_eq [DecidableEq V] : ExtremeEights.old e = univ.image (name e) := by
  ext v
  simp only [ExtremeEights.old, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, a⟩, rfl⟩
    have split : ∀ i : Fin 12, i = 0 ∨ i = 1 ∨ ∃ j, i = wing j := by decide
    have spl : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases split i with rfl | rfl | ⟨j, rfl⟩
    · rcases spl a with rfl | rfl | rfl
      exacts [⟨.inl 0, rfl⟩, ⟨.inl 1, rfl⟩, ⟨.inl 2, rfl⟩]
    · rcases spl a with rfl | rfl | rfl
      exacts [⟨.inl 0, h.hub.symm⟩, ⟨.inl 3, rfl⟩, ⟨.inl 4, rfl⟩]
    · rcases spl a with rfl | rfl | rfl
      exacts [⟨.inl (star j).succ, (h.mid j).symm⟩, ⟨.inr (j, 0), rfl⟩, ⟨.inr (j, 1), rfl⟩]
  · rintro ⟨i | ⟨i, a⟩, rfl⟩
    · refine Fin.cases ⟨(0, 0), rfl⟩ (fun k => ⟨(home k, spot k), (centre_eq e k).symm⟩) i
    · exact ⟨(wing i, a.succ), rfl⟩

/-- **25 different rays.** -/
theorem Crossed.old_card : (ExtremeEights.old e).card = 25 := by
  classical
  rw [h.old_eq, card_image_of_injective _ h.name_injective]; rfl

end CrossedStars
