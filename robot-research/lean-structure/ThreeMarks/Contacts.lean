import OneDoubledRay.Apply
import TwoMoreLines.Statement

/-!
# Right angles across disjoint bases, counted from the bound on contacts (057r)
-/

open scoped InnerProductSpace
open Classical
open Finset

namespace ThreeMarks

open TriangleRules (E)
open RotatingSectors (IsB)
open TwoMoreLines (DisjointBases contacts ContactBound)

variable {V : Type} [Fintype V] {x : V → E}

/-- **Every base on the union is in the list.** -/
def Full (x : V → E) (T : Finset (Finset V)) : Prop := ∀ t, IsB x t → (∀ v ∈ t, ∃ s ∈ T, v ∈ s) → t ∈ T

/-- The bases of the list are disjoint. -/
def Apart (T : Finset (Finset V)) : Prop := ∀ s ∈ T, ∀ t ∈ T, ∀ v, v ∈ s → v ∈ t → s = t

omit [Fintype V] in
theorem ne_of_orth (hx : BowTies.IsRays x) {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) : u ≠ v := by rintro rfl; exact hx.1 _ (inner_self_eq_zero.1 h)

/-- Two disjoint bases have at most one right angle across. -/
theorem once (hx : BowTies.IsRays x) {s t : Finset V} (hs : IsB x s) (ht : IsB x t) (dis : ∀ v ∈ s, v ∉ t) {a a' b b' : V} (ha : a ∈ s) (ha' : a' ∈ s) (hb : b ∈ t) (hb' : b' ∈ t)
    (o : ⟪x a, x b⟫_ℝ = 0) (o' : ⟪x a', x b'⟫_ℝ = 0) : a = a' ∧ b = b' := by
  have third : ∀ {s : Finset V} {a b b' : V}, IsB x s → b ∈ s → b' ∈ s → b ≠ b' → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x b'⟫_ℝ = 0 → a ∈ s := by
    intro s a b b' hs hb hb' ne o o'
    obtain ⟨c, hc⟩ : ((s.erase b).erase b').Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_erase.2 ⟨ne.symm, hb'⟩), card_erase_of_mem hb, hs.1]; norm_num
    obtain ⟨c1, c2⟩ := mem_erase.1 hc
    obtain ⟨c3, c4⟩ := mem_erase.1 c2
    by_contra n
    have ac : a ≠ c := by rintro rfl; exact n c4
    exact ne (OneDoubledRay.common hx ac o o' (hs.2 c c4 b hb c3) (hs.2 c c4 b' hb' c1))
  by_cases e : a = a'
  · subst e
    refine ⟨rfl, ?_⟩
    by_contra n
    exact dis a ha (third ht hb hb' n o o')
  · exfalso
    by_cases e' : b = b'
    · subst e'
      exact dis b (third hs ha ha' e (by rw [real_inner_comm]; exact o) (by rw [real_inner_comm]; exact o')) hb
    · -- a four-cycle
      have n : a ≠ b' := fun h => dis a ha (h ▸ hb')
      exact dis a' ha' (by
        have := OneDoubledRay.common hx n (u := a') (u' := b) (hs.2 a ha a' ha' e) o (by rw [real_inner_comm]; exact o') (ht.2 b' hb' b hb (Ne.symm e'))
        rw [this]; exact hb)

/-- The right angles (ordered pairs) across the bases of `T`. -/
noncomputable def across (x : V → E) (T : Finset (Finset V)) : Finset (V × V) :=
  {p | ⟪x p.1, x p.2⟫_ℝ = 0 ∧ ∃ s ∈ T, ∃ t ∈ T, s ≠ t ∧ p.1 ∈ s ∧ p.2 ∈ t}

theorem across_le (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (full : Full x T) (ap : Apart T) {N : ℕ} (H : ContactBound #T N) :
    #(across x T) ≤ 2 * N := by
  let f : Fin #T ≃ T := T.equivFin.symm
  have g : ∀ t : T, ∃ q : Fin 3 → V, Function.Injective q ∧ ∀ v, v ∈ t.1 ↔ ∃ i, q i = v := fun t => by
    let q := (t.1.equivFinOfCardEq (hT t.1 t.2).1).symm
    refine ⟨fun i => (q i).1, fun i j h => q.injective (Subtype.ext h), fun v => ⟨fun h => ⟨q.symm ⟨v, h⟩, by simp⟩, ?_⟩⟩
    rintro ⟨i, rfl⟩; exact (q i).2
  choose q qi qm using g
  let e : Fin #T → Fin 3 → E := fun i a => x (q (f i) a)
  have qin : ∀ i a, q (f i) a ∈ (f i).1 := fun i a => (qm _ _).2 ⟨a, rfl⟩
  have fne : ∀ {i j}, i ≠ j → (f i).1 ≠ (f j).1 := fun h k => h (f.injective (Subtype.ext k))
  have D : DisjointBases e := by
    refine ⟨fun i a => hx.1 _, fun i a b ab => (hT _ (f i).2).2 _ (qin i a) _ (qin i b) fun h => ab (qi _ h), fun i j ij a b r => ?_, fun i j l ij il jl a b c => ?_⟩
    · refine hx.2 _ _ (fun h => fne ij (ap _ (f i).2 _ (f j).2 _ (qin i a) ?_)) r
      rw [h]; exact qin j b
    · rintro ⟨h1, h2, h3⟩
      have n1 := ne_of_orth hx h1
      have n2 := ne_of_orth hx h2
      have n3 := ne_of_orth hx h3
      have B : IsB x {q (f i) a, q (f j) b, q (f l) c} := by
        refine ⟨card_eq_three.2 ⟨_, _, _, n1, n2, n3, rfl⟩, ?_⟩
        intro u hu v hv uv
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact absurd rfl uv | assumption | (rw [real_inner_comm]; assumption)
      have m := full _ B fun v hv => by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨_, (f i).2, qin i a⟩
        · exact ⟨_, (f j).2, qin j b⟩
        · exact ⟨_, (f l).2, qin l c⟩
      have t1 := ap _ m _ (f i).2 (q (f i) a) (by simp) (qin i a)
      have t2 := ap _ m _ (f j).2 (q (f j) b) (by simp) (qin j b)
      exact fne ij (t1.symm.trans t2)
  have bd := H e D
  let C : Finset (Fin #T × Fin #T) := {p | p.1 < p.2 ∧ ∃ a b, ⟪e p.1 a, e p.2 b⟫_ℝ = 0}
  have cC : #C ≤ N := by
    have : #C = contacts e := by unfold contacts; exact congrArg _ (by ext p; simp [C])
    rw [this]; exact bd
  let F : Fin #T × Fin #T → Finset (V × V) := fun r => {p | p.1 ∈ (f r.1).1 ∧ p.2 ∈ (f r.2).1 ∧ ⟪x p.1, x p.2⟫_ℝ = 0}
  have sub : across x T ⊆ (C ∪ C.image Prod.swap).biUnion F := fun p hp => by
    obtain ⟨-, o, s, hs, t, ht, st, h1, h2⟩ := mem_filter.1 hp
    obtain ⟨i, hi⟩ := f.surjective ⟨s, hs⟩
    obtain ⟨j, hj⟩ := f.surjective ⟨t, ht⟩
    have h1' : p.1 ∈ (f i).1 := by rw [hi]; exact h1
    have h2' : p.2 ∈ (f j).1 := by rw [hj]; exact h2
    obtain ⟨a, ha⟩ := (qm _ _).1 h1'
    obtain ⟨b, hb⟩ := (qm _ _).1 h2'
    have ij : i ≠ j := by rintro rfl; exact st (congrArg Subtype.val (hi.symm.trans hj))
    refine mem_biUnion.2 ⟨(i, j), ?_, mem_filter.2 ⟨mem_univ _, h1', h2', o⟩⟩
    rcases lt_or_gt_of_ne ij with h | h
    · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, h, a, b, ?_⟩)
      change ⟪x (q (f i) a), x (q (f j) b)⟫_ℝ = 0
      rw [ha, hb]; exact o
    · refine mem_union_right _ (mem_image.2 ⟨(j, i), mem_filter.2 ⟨mem_univ _, h, b, a, ?_⟩, rfl⟩)
      change ⟪x (q (f j) b), x (q (f i) a)⟫_ℝ = 0
      rw [ha, hb, real_inner_comm]; exact o
  have one : ∀ r ∈ C ∪ C.image Prod.swap, #(F r) ≤ 1 := fun r hr => by
    have n : r.1 ≠ r.2 := by
      rcases mem_union.1 hr with h | h
      · exact (mem_filter.1 h).2.1.ne
      · obtain ⟨r', h', rfl⟩ := mem_image.1 h
        exact (mem_filter.1 h').2.1.ne'
    refine card_le_one.2 fun p hp p' hp' => ?_
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 hp
    obtain ⟨-, b1, b2, b3⟩ := mem_filter.1 hp'
    have := once hx (hT _ (f r.1).2) (hT _ (f r.2).2) (fun v h h' => fne n (ap _ (f r.1).2 _ (f r.2).2 v h h')) a1 b1 a2 b2 a3 b3
    exact Prod.ext this.1 this.2
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum one).trans ?_))
  rw [sum_const, smul_eq_mul, mul_one]
  have := card_union_le C (C.image Prod.swap)
  have := card_image_le (s := C) (f := Prod.swap)
  omega

end ThreeMarks
