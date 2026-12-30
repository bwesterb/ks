import AtMost37.RowB
import EndPrices.Main

/-!
# At most 37 extra right angles: the theorems

Proofs of the statements of `Statement.lean`.
-/

namespace AtMost37

open Classical TriangleRules
open EndPrices
open BowTies ThreeLoose

set_option linter.unusedSectionVars false
set_option linter.deprecated false

theorem layoutTheorem : LayoutTheorem := fun _ _ h => layout_le h

section
variable {V : Type} [Fintype V] {x : V → E} {L : Fin 3 → Fin 3 → V} {W : Fin 4 → Fin 5 → V}

/-- The place of a wing in the list of the five rays of its bow-tie. -/
def wp : Fin 2 → Fin 2 → Fin 5
  | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 3 | 1, 1 => 4

/-- The ray at a place. -/
def at_ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V) : P → V
  | .c i => W i 0
  | .w i h a => W i (wp h a)
  | .l j a => L j a

theorem at_bijective (hx : IsRays x) (hP : Pieces x L W) : Function.Bijective (at_ L W) := by
  have hinj : Function.Injective (at_ L W) := by
    have key : ∀ h a, wp h a ≠ 0 := by decide
    have key2 : ∀ h a h' a', wp h a = wp h' a' → h = h' ∧ a = a' := by decide
    have tie_eq : ∀ i k a b, W i a = W k b → i = k ∧ a = b := by
      intro i k a b e
      by_cases hik : i = k
      · subst hik; exact ⟨rfl, (hP.bowtie i).different e⟩
      · exact absurd e (hP.apart_WW i k hik a b)
    rintro (i | ⟨i, h, a⟩ | ⟨j, a⟩) (k | ⟨k, h', a'⟩ | ⟨j', a'⟩) e <;> simp only [at_] at e
    · rw [(tie_eq _ _ _ _ e).1]
    · exact absurd (tie_eq _ _ _ _ e).2.symm (key _ _)
    · exact absurd e.symm (hP.apart_LW _ _ _ _)
    · exact absurd (tie_eq _ _ _ _ e).2 (key _ _)
    · obtain ⟨rfl, e2⟩ := tie_eq _ _ _ _ e
      obtain ⟨rfl, rfl⟩ := key2 _ _ _ _ e2
      rfl
    · exact absurd e.symm (hP.apart_LW _ _ _ _)
    · exact absurd e (hP.apart_LW _ _ _ _)
    · exact absurd e (hP.apart_LW _ _ _ _)
    · by_cases hj : j = j'
      · subst hj; rw [(hP.base j).inj hx e]
      · exact absurd e (hP.apart_LL _ _ hj _ _)
  refine ⟨hinj, fun v => ?_⟩
  rcases hP.cover v with ⟨j, a, rfl⟩ | ⟨i, a, rfl⟩
  · exact ⟨.l j a, rfl⟩
  · have key : ∀ a : Fin 5, a = 0 ∨ ∃ h b, a = wp h b := by decide
    rcases key a with rfl | ⟨h, b, rfl⟩
    · exact ⟨.c i, rfl⟩
    · exact ⟨.w i h b, rfl⟩

/-- **From space to `Layout`.** -/
theorem layout_of_pieces (hx : IsRays x) (hP : Pieces x L W)
    (hr : ∀ v u, Partner (orthGraph x) v u → kk (orthGraph x) v + kk (orthGraph x) u ≤ 7) :
    Layout (orthGraph x) (Equiv.ofBijective _ (at_bijective hx hP)) := by
  have hemb : IsEmbedding (orthGraph x) x := ⟨hx.ne_zero, hx.not_parallel, fun _ _ a => a.2⟩
  have inj := (at_bijective hx hP).1
  refine ⟨noSquare_of hemb, ?_, ?_, ?_, hr⟩
  · intro a b hab
    refine ⟨fun e => same_ne hab (inj e), ?_⟩
    change Orth x (at_ L W a) (at_ L W b)
    have hc : ∀ h a, ∃ k, InHalf k 0 ∧ InHalf k (wp h a) := by decide
    have hw : ∀ h a b, ∃ k, InHalf k (wp h a) ∧ InHalf k (wp h b) := by decide
    have key : ∀ h a, wp h a ≠ 0 := by decide
    have key2 : ∀ h a h' a', wp h a = wp h' a' → h = h' ∧ a = a' := by decide
    cases a <;> cases b <;> simp only [Same] at hab
    · obtain rfl := hab
      obtain ⟨k, h1, h2⟩ := hc _ _
      exact (hP.bowtie _).orth h1 h2 (key _ _).symm
    · obtain rfl := hab
      obtain ⟨k, h1, h2⟩ := hc _ _
      exact (hP.bowtie _).orth h2 h1 (key _ _)
    · obtain ⟨rfl, rfl, hne⟩ := hab
      obtain ⟨k, h1, h2⟩ := hw _ _ _
      exact (hP.bowtie _).orth h1 h2 fun e => hne (key2 _ _ _ _ e).2
    · obtain ⟨rfl, hne⟩ := hab
      exact hP.base _ _ _ hne
  · intro a b d h1 h2 h3
    have hne : a ≠ b := fun e => h1.1 (by rw [e])
    have hB : IsBase x ![at_ L W a, at_ L W b, at_ L W d] := by
      have o1 : Orth x (at_ L W a) (at_ L W b) := h1.2
      have o2 : Orth x (at_ L W a) (at_ L W d) := h2.2
      have o3 : Orth x (at_ L W b) (at_ L W d) := h3.2
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij | assumption | exact o1.symm | exact o2.symm | exact o3.symm
    rcases hP.only _ hB with ⟨j, hj⟩ | ⟨i, k, hk⟩
    · obtain ⟨a', ha⟩ := hj 0
      obtain ⟨b', hb⟩ := hj 1
      have ea : a = .l j a' := inj ha
      have eb : b = .l j b' := inj hb
      subst ea eb
      exact ⟨rfl, fun e => hne (by rw [e])⟩
    · obtain ⟨a', ha', ha⟩ := hk 0
      obtain ⟨b', hb', hb⟩ := hk 1
      have key : ∀ (k : Fin 2) (a : Fin 5), InHalf k a → a = 0 ∨ ∃ b, a = wp k b := by decide
      rcases key k a' ha' with rfl | ⟨a', rfl⟩ <;> rcases key k b' hb' with rfl | ⟨b', rfl⟩
      · exact absurd ((show a = .c i from inj ha).trans (show b = .c i from inj hb).symm) hne
      · rw [show a = .c i from inj ha, show b = .w i k b' from inj hb]; rfl
      · rw [show a = .w i k a' from inj ha, show b = .c i from inj hb]; rfl
      · have ea : a = .w i k a' := inj ha
        have eb : b = .w i k b' := inj hb
        subst ea eb
        exact ⟨rfl, rfl, fun e => hne (by rw [e])⟩
  · intro i k hik
    refine le_trans ?_ (bowties_pairs_le_three hx (hP.bowtie i) (hP.bowtie k) (hP.apart_WW i k hik))
    let num : P → Fin 5 := fun | .c _ => 0 | .w _ h a => wp h a | .l _ _ => 0
    have hn : ∀ i v, inTie i v → at_ L W v = W i (num v) := by
      intro i v hv
      cases v with
      | c k => obtain rfl : k = i := hv; rfl
      | w k h a => obtain rfl : k = i := hv; rfl
      | l _ _ => exact hv.elim
    refine Finset.card_le_card_of_injOn (fun p => (num p.1, num p.2)) ?_ ?_
    · intro p hp
      obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have : Orth x (at_ L W p.1) (at_ L W p.2) := h3.2
      rwa [hn i _ h1, hn k _ h2] at this
    · intro p hp p' hp' e
      obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      obtain ⟨-, h1', h2', -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp')
      rw [Prod.mk.injEq] at e
      refine Prod.ext (inj ?_) (inj ?_)
      · rw [hn i _ h1, hn i _ h1', e.1]
      · rw [hn k _ h2, hn k _ h2', e.2]

/-- The eleven bases. -/
theorem flat_eleven (hx : IsRays x) (hP : Pieces x L W) :
    EndPrices.Flat (orthGraph x) ∧ (bases (orthGraph x)).card ≤ 11 := by
  refine ⟨fun v => ?_, (Mates.card_pieces hx hP).2⟩
  have h1 : numBases (orthGraph x) v ≤ 2 := (SharedWinner.flat_of_pieces hx hP).two v
  have : 1 ≤ numBases (orthGraph x) v := by
    rcases hP.cover v with ⟨j, a, rfl⟩ | ⟨i, a, rfl⟩
    · exact Finset.card_pos.2 ⟨_, mem_basesAt.2 ⟨image_base hx (hP.base j),
        Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩⟩
    · obtain ⟨k, hk⟩ := exists_half a
      obtain ⟨g, -, hg, hb⟩ := (hP.bowtie i).half k
      obtain ⟨c, rfl⟩ := hg a hk
      exact Finset.card_pos.2 ⟨_, mem_basesAt.2 ⟨image_base hx hb, Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩⟩⟩
  omega

end

theorem untouchedTheorem : UntouchedTheorem := by
  intro V _ x hx L W hP hr
  obtain ⟨hf, hT⟩ := flat_eleven hx hP
  have hN : NoSquare (orthGraph x) := noSquare_of (x := x) ⟨hx.ne_zero, hx.not_parallel, fun _ _ a => a.2⟩
  refine layout_le (layout_of_pieces hx hP fun v u hvu => ?_)
  have := pair_flat hf hN hvu (hr v u hvu)
  omega

theorem atMost37Theorem : AtMost37Theorem := fun x h L W hP =>
  untouchedTheorem x h.isRays L W hP fun _ _ hvu => four_left h.embedding h.uncol hvu

theorem atMost37Smallest : AtMost37Smallest := by
  intro V _ x h hn hT hl
  obtain ⟨b, L, W, hP, hb⟩ := ThreeLoose.pieces_of_count h hl (by omega)
  obtain rfl : b = 4 := by omega
  exact ⟨SharedWinner.thirtyTwoPieces x h.ks L W hP, atMost37Theorem x h.ks L W hP⟩

end AtMost37
