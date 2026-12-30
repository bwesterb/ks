import TwoWinners.Statement
import BowTies.Main

/-! # The combinatorial theorem: from the weakest winner to the strongest -/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwoWinners

section
variable {V : Type} {α : Type*}

/-- **The greedy choice**: along a well-founded relation `r`, a vertex with the property `P` is chosen unless
a chosen vertex comes before it. -/
theorem exists_greedy (r : V → V → Prop) (hr : WellFounded r) (P : V → Prop) :
    ∃ D : Set V, ∀ v, v ∈ D ↔ P v ∧ ∀ u, r u v → u ∉ D := by
  let F : ∀ v, (∀ u, r u v → Prop) → Prop := fun v ih => P v ∧ ∀ u (h : r u v), ¬ih u h
  refine ⟨{v | hr.fix F v}, fun v => ?_⟩
  change hr.fix F v ↔ _
  rw [hr.fix_eq]
  rfl

/-- **The core**, for sets of any kind (not only bases) and any choice of the eligible vertices `Q`: `win t` is an
eligible strongest vertex of `t`.  There is a set `D` of winners without two joined vertices such that every
`t ∈ T` missed by `D` has a winner joined to the winner of another member, neither in the other member. -/
theorem greedy_core [Finite V] [LinearOrder α] (G : SimpleGraph V) (T : Set (Finset V)) (f : V → α)
    (Q : V → Prop) (tie : ∀ v u, G.Adj v u → f v ≠ f u)
    (hw : ∀ t ∈ T, ∃ v ∈ t, Q v ∧ ∀ w ∈ t, Q w → w ≠ v → f w < f v) :
    ∃ D : Set V, (∀ a ∈ D, ∀ b ∈ D, ¬G.Adj a b) ∧ (∀ a ∈ D, Q a) ∧
      ∀ B ∈ T, (∀ v ∈ B, v ∉ D) → ∃ A ∈ T, ∃ a b, (a ∈ A ∧ Q a ∧ ∀ w ∈ A, Q w → w ≠ a → f w < f a) ∧
        (b ∈ B ∧ Q b ∧ ∀ w ∈ B, Q w → w ≠ b → f w < f b) ∧ G.Adj a b ∧ a ∉ B ∧ b ∉ A := by
  let W : V → Prop := fun v => ∃ t ∈ T, v ∈ t ∧ Q v ∧ ∀ w ∈ t, Q w → w ≠ v → f w < f v
  have wf : WellFounded fun u v => G.Adj u v ∧ f u < f v :=
    (show IsStrictOrder V (InvImage (· < ·) f) from
      { irrefl := fun a => lt_irrefl (f a), trans := fun _ _ _ => lt_trans }) |> fun _ =>
        (Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) f)).mono fun _ _ h => h.2
  obtain ⟨D, hD⟩ := exists_greedy _ wf W
  refine ⟨D, fun a ha b hb hab => ?_, fun a ha => ?_, fun B hB hm => ?_⟩
  · rcases lt_or_gt_of_ne (tie a b hab) with h | h
    · exact ((hD b).1 hb).2 a ⟨hab, h⟩ ha
    · exact ((hD a).1 ha).2 b ⟨hab.symm, h⟩ hb
  · obtain ⟨t, -, -, h, -⟩ := ((hD a).1 ha).1; exact h
  · obtain ⟨b, hb, qb, hbm⟩ := hw B hB
    have := mt (hD b).2 (hm b hb)
    push Not at this
    obtain ⟨a, ⟨hab, hlt⟩, ha⟩ := this ⟨B, hB, hb, qb, hbm⟩
    obtain ⟨A, hA, haA, qa, ham⟩ := ((hD a).1 ha).1
    exact ⟨A, hA, a, b, ⟨haA, qa, ham⟩, ⟨hb, qb, hbm⟩, hab, fun h => hm a h ha,
      fun h => lt_asymm hlt (ham b h qb hab.ne')⟩

theorem disjoint_of {G : SimpleGraph V} {T : Finset (Finset V)} (hc : ∀ t ∈ T, G.IsClique t) (hs : Separate G T)
    {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) (h1 : a ∉ B)
    (h2 : b ∉ A) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro z zA zB
  have hbz : b ≠ z := fun h => h2 (h ▸ zA)
  have := hs A hA b h2 a ha z zA hab.symm (hc B hB hb zB hbz)
  exact h1 (this ▸ zB)

end

theorem selection : SelectionTheorem := by
  intro V α _ _ G T f hc hs tie hG
  obtain ⟨D, h1, -, h3⟩ := greedy_core G (T : Set (Finset V)) f (fun _ => True) tie fun t ht => by
    obtain ⟨v, hv, hm⟩ := t.exists_max_image f (hc t ht).1
    exact ⟨v, hv, trivial, fun w hw _ hwv => (hm w hw).lt_of_ne (tie w v ((hc t ht).2 hw hv hwv))⟩
  obtain ⟨B, hB, hm⟩ := hG D h1
  obtain ⟨A, hA, a, b, ⟨a1, -, a2⟩, ⟨b1, -, b2⟩, hab, n1, n2⟩ := h3 B hB hm
  exact ⟨A, hA, B, hB, a, b, disjoint_of (fun t ht => (hc t ht).2) hs hA hB a1 b1 hab n1 n2,
    ⟨a1, fun w hw => a2 w hw trivial⟩, ⟨b1, fun w hw => b2 w hw trivial⟩, hab⟩

theorem selection_iff : SelectionIff := by
  intro V _ G T hc hs
  refine ⟨fun hG f hf => selection G T f hc hs (fun v u h => hf.ne h.ne) hG, fun h c hi => ?_⟩
  by_contra hn
  push Not at hn
  have := Fintype.ofFinite V
  let e := Fintype.equivFin V
  -- the ones above all zeros
  let f : V → ℕ := fun v => if v ∈ c then Fintype.card V + e v else e v
  have fc : ∀ v ∈ c, f v = Fintype.card V + e v := fun v h => if_pos h
  have fn : ∀ v, v ∉ c → f v = e v := fun v h => if_neg h
  have hf : Function.Injective f := by
    intro v w hvw
    have h1 := (e v).2; have h2 := (e w).2
    by_cases hv : v ∈ c <;> by_cases hw : w ∈ c
    · rw [fc v hv, fc w hw] at hvw; exact e.injective (Fin.ext (by omega))
    · rw [fc v hv, fn w hw] at hvw; omega
    · rw [fn v hv, fc w hw] at hvw; omega
    · rw [fn v hv, fn w hw] at hvw; exact e.injective (Fin.ext hvw)
  have key : ∀ t ∈ T, ∀ a, Winner f t a → a ∈ c := by
    intro t ht a ha
    obtain ⟨v, hv, hvc⟩ := hn t ht
    by_contra hac
    have hva : v ≠ a := fun h => hac (h ▸ hvc)
    have := ha.2 v hv hva
    rw [fc v hvc, fn a hac] at this
    have := (e a).2; omega
  obtain ⟨A, hA, B, hB, a, b, -, ha, hb, hab⟩ := h f hf
  exact hi a (key A hA a ha) b (key B hB b hb) hab

theorem fixed_one : FixedOne := by
  intro V α _ _ G T v f hc hs tie hG
  obtain ⟨D, h1, h2, h3⟩ := greedy_core G {t | t ∈ T ∧ v ∉ t} f (fun a => ¬G.Adj v a) tie fun t ht => by
    obtain ⟨ht, hv⟩ := ht
    have ne : (t.filter fun a => ¬G.Adj v a).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (hc t ht).1
      exact hab (hs t ht v hv a ha b hb (not_not.1 (h ha)) (not_not.1 (h hb)))
    obtain ⟨a, ha, hm⟩ := Finset.exists_max_image _ f ne
    rw [Finset.mem_filter] at ha
    exact ⟨a, ha.1, ha.2, fun w hw qw hwa => (hm w (Finset.mem_filter.2 ⟨hw, qw⟩)).lt_of_ne
      (tie w a ((hc t ht).2 hw ha.1 hwa))⟩
  obtain ⟨B, hB, hm⟩ := hG (insert v D) (Set.mem_insert _ _) (by
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact G.irrefl hab
    · exact h2 b hb hab
    · exact h2 a ha hab.symm
    · exact h1 a ha b hb hab)
  have hvB : v ∉ B := fun h => hm v h (Set.mem_insert _ _)
  obtain ⟨A, ⟨hA, hvA⟩, a, b, ⟨a1, a0, a2⟩, ⟨b1, b0, b2⟩, hab, n1, n2⟩ :=
    h3 B ⟨hB, hvB⟩ fun w hw h => hm w hw (Set.mem_insert_of_mem _ h)
  exact ⟨A, hA, B, hB, a, b, hvA, hvB, disjoint_of (fun t ht => (hc t ht).2) hs hA hB a1 b1 hab n1 n2,
    ⟨a1, a0, a2⟩, ⟨b1, b0, b2⟩, hab⟩

/-! ### When a list is separate -/

theorem separate_of_no_square {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)}
    (h4 : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬G.Adj d a)
    (hT : ∀ t ∈ T, 3 ≤ t.card ∧ G.IsClique t) : Separate G T := by
  intro t ht y hy x hx z hz hyx hyz
  by_contra hxz
  obtain ⟨h3, hc⟩ := hT t ht
  obtain ⟨w, hw, hwn⟩ : ∃ w ∈ t, w ∉ ({x, z} : Finset V) := by
    by_contra h
    push Not at h
    have := (Finset.card_le_card h).trans Finset.card_le_two
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
  exact h4 y x w z (fun h => hy (h ▸ hw)) hxz hyx (hc hx hw (Ne.symm hwn.1)) (hc hw hz hwn.2) hyz.symm

theorem separate_of_rays {V : Type} {x : V → E} {T : Finset (Finset V)} (hx : BowTies.IsRays x)
    (hT : Turns.Bases x T) : Separate (orthGraph x) T :=
  separate_of_no_square (fun _ _ _ _ ac bd h1 h2 h3 h4 =>
    BowTies.no_ring_of_four hx ac bd h1.2 h2.2 h3.2 h4.2)
    fun t ht => ⟨(hT t ht).card_eq.ge, (hT t ht).isClique⟩

end TwoWinners
