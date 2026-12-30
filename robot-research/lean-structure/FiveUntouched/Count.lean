import FiveUntouched.Extra

/-!
# Counting the rays (math-model 024c "Nineteen fixed rays", 024d "At most one extra horizontal pair can matter")
-/

open Classical Ring

namespace FiveUntouched
namespace Core
variable {V : Type} [Fintype V] {F : Flat V} (C : Core F)

/-- Free slopes orthogonal to the horizontal ray `u`. -/
noncomputable def fr (u : V) : Finset V := {q | ¬C.core q ∧ F.z q = 1 ∧ pd (F.p u) (F.p q) = 0}

theorem card_core : (Finset.univ.filter C.core).card = 19 := by
  let f : Unit ⊕ (Fin 4 × Fin 3) ⊕ (Fin 3 × Fin 2) → V
    | .inl _ => F.o
    | .inr (.inl x) => C.w x.1 x.2
    | .inr (.inr x) => C.h x.1 x.2
  have ow : ∀ q i, F.o ≠ C.w q i := fun q i h => by
    have := C.pw q i; rw [← h, F.po] at this; exact rot_ne (C.P0 i) this.symm
  have oh : ∀ i s, F.o ≠ C.h i s := fun i s h => by have := C.zh i s; rw [← h, F.zo] at this; norm_num at this
  have wh : ∀ q i j s, C.w q i ≠ C.h j s := fun q i j s h => by
    have := C.zh j s; rw [← h, C.zw] at this; norm_num at this
  have hinj : Function.Injective f := by
    rintro (a | ⟨a1, a2⟩ | ⟨a1, a2⟩) (b | ⟨b1, b2⟩ | ⟨b1, b2⟩) h
    · rfl
    · exact absurd h (ow _ _)
    · exact absurd h (oh _ _)
    · exact absurd h.symm (ow _ _)
    · obtain ⟨rfl, rfl⟩ := C.w_inj h; rfl
    · exact absurd h (wh _ _ _ _)
    · exact absurd h.symm (oh _ _)
    · exact absurd h.symm (wh _ _ _ _)
    · by_cases e : a1 = b1
      · subst e
        have := C.h_ne' a1
        change C.h a1 a2 = C.h a1 b2 at h
        fin_cases a2 <;> fin_cases b2 <;> first | rfl | exact absurd h this | exact absurd h.symm this
      · exact absurd h (C.h_ne e _ _)
  have : Finset.univ.filter C.core = Finset.univ.image f := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨q, i, rfl⟩ | ⟨i, t, rfl⟩)
      · exact ⟨.inl (), rfl⟩
      · exact ⟨.inr (.inl (q, i)), rfl⟩
      · exact ⟨.inr (.inr (i, t)), rfl⟩
    · rintro ⟨(a | ⟨a1, a2⟩ | ⟨a1, a2⟩), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  rw [this, Finset.card_image_of_injective _ hinj]; rfl

/-- The nineteen fixed rays, further horizontal rays, and the free slopes on all lines are different rays. -/
theorem count (E : Finset V) (hz : ∀ u ∈ E, F.z u = 0) (hn : ∀ u ∈ E, ∀ i s, u ≠ C.h i s) :
    19 + E.card + ((∑ i, ∑ s, (C.fr (C.h i s)).card) + ∑ u ∈ E, (C.fr u).card) ≤ Fintype.card V := by
  let hs : Finset V := Finset.univ.image fun x : Fin 3 × Fin 2 => C.h x.1 x.2
  have inj : Function.Injective fun x : Fin 3 × Fin 2 => C.h x.1 x.2 := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    by_cases e : a1 = b1
    · subst e
      have := C.h_ne' a1
      change C.h a1 a2 = C.h a1 b2 at h
      fin_cases a2 <;> fin_cases b2 <;> first | rfl | exact absurd h this | exact absurd h.symm this
    · exact absurd h (C.h_ne e _ _)
  have hsE : Disjoint hs E := by
    rw [Finset.disjoint_left]
    intro u hu hE
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hu
    exact hn _ hE _ _ rfl
  have hzH : ∀ u ∈ hs ∪ E, F.z u = 0 := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hu; exact C.zh _ _
    · exact hz u hu
  have s1 : ∑ i, ∑ s, (C.fr (C.h i s)).card = ∑ u ∈ hs, (C.fr u).card := by
    rw [Finset.sum_image (fun _ _ _ _ h => inj h), Fintype.sum_prod_type]
  have dis : (↑(hs ∪ E) : Set V).PairwiseDisjoint C.fr := by
    intro u hu w hw huw
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq hq'
    simp only [fr, Finset.mem_filter, Finset.mem_univ, true_and] at hq hq'
    have q0 : F.p q ≠ 0 := F.p_ne fun e => hq.1 (Or.inl e)
    exact huw (Flat.hor_eq (hzH u hu) (hzH w hw) q0 hq.2.2 hq'.2.2)
  rw [s1, ← Finset.sum_union hsE, ← Finset.card_biUnion dis, ← C.card_core, ← Finset.card_union_of_disjoint,
    ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_univ _
  · rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨u, -, hq'⟩ := Finset.mem_biUnion.1 hq'
    simp only [fr, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
    rcases Finset.mem_union.1 hq with hq | hq
    · exact hq'.1 (Finset.mem_filter.1 hq).2
    · have := hz q hq; rw [hq'.2.1] at this; norm_num at this
  · rw [Finset.disjoint_left]
    intro q hq hq'
    rcases (Finset.mem_filter.1 hq).2 with rfl | ⟨n, i, rfl⟩ | ⟨i, t, rfl⟩
    · have := hz _ hq'; rw [F.zo] at this; norm_num at this
    · have := hz _ hq'; rw [C.zw] at this; norm_num at this
    · exact hn _ hq' _ _ rfl

variable {C}

/-- A horizontal ray that is not fixed is not orthogonal to an orbit slope. -/
theorem noncore_perp {u : V} (hz : F.z u = 0) (hn : ∀ i s, u ≠ C.h i s) (q : Fin 4) (i : Fin 3) :
    pd (F.p u) (rot q (C.P i)) ≠ 0 := fun h =>
  hn i (par q) (Flat.hor_eq hz (C.zh _ _) (rot_ne (C.P0 i)) h ((C.h_perp _ _ _).2 rfl))

/-- A base with two slopes at such a ray has two free rays. -/
theorem busy_two {u : V} (hz : F.z u = 0) (hn : ∀ i s, u ≠ C.h i s) (hb : Busy F u) : 2 ≤ (C.fr u).card := by
  obtain ⟨q, q', k⟩ := hb
  have ne : q ≠ q' := by rintro rfl; have := k.opp; have := pd_self_nonneg (F.p q); linarith
  have free : ∀ q q', F.Pair u q q' → q ∈ C.fr u := by
    intro q q' k
    simp only [fr, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hc => ?_, k.zq, k.hq⟩
    obtain ⟨n, i, rfl⟩ := core_pair k hc
    have := k.hq; rw [C.pw] at this; exact noncore_perp hz hn n i this
  rw [← Finset.card_pair ne]
  refine Finset.card_le_card fun y hy => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact free _ _ k
  · exact free _ _ k.symm

end Core
end FiveUntouched
