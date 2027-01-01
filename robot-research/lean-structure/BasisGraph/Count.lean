import BasisGraph.Recover

/-! # The number of colourings of the bases alone (section 1) -/

open Finset
open scoped Classical

namespace BasisGraph

variable {B R : Type*} [Fintype B] [Fintype R] {t : B → Finset R}

/-- A family of pairwise disjoint maximal cliques with at least two bases each. -/
def Family (K : SimpleGraph B) (F : Finset (Finset B)) : Prop := (∀ C ∈ F, Big K C) ∧ ∀ C ∈ F, ∀ D ∈ F, C ≠ D → Disjoint C D

/-- The cliques used by a choice. -/
noncomputable def used (t : B → Finset R) (S : Finset R) : Finset (Finset B) := {r ∈ S | 2 ≤ #(star t r)}.image (star t)
/-- The bases left uncovered. -/
noncomputable def rest (F : Finset (Finset B)) : Finset B := {b | ∀ C ∈ F, b ∉ C}

theorem choice_uniq {S : Finset R} (h : Choice t S) {b : B} {r s : R} (hr : r ∈ S) (hs : s ∈ S) (rb : r ∈ t b) (sb : s ∈ t b) : r = s :=
  card_le_one.1 (h b).le r (mem_inter.2 ⟨hr, rb⟩) s (mem_inter.2 ⟨hs, sb⟩)

theorem used_family (h : Str t) {S : Finset R} (c : Choice t S) : Family (H t) (used t S) := by
  have k : ∀ C ∈ used t S, ∃ r ∈ S, 2 ≤ #(star t r) ∧ star t r = C := fun C hC => by
    obtain ⟨r, hr, e⟩ := mem_image.1 hC; exact ⟨r, (mem_filter.1 hr).1, (mem_filter.1 hr).2, e⟩
  refine ⟨fun C hC => ?_, fun C hC D hD n => ?_⟩
  · obtain ⟨r, -, c2, e⟩ := k C hC; exact (big_iff h C).2 ⟨r, c2, e⟩
  · obtain ⟨r, hr, -, rfl⟩ := k C hC; obtain ⟨s, hs, -, rfl⟩ := k D hD
    refine disjoint_left.2 fun b hb hb' => n ?_
    rw [choice_uniq c hr hs (mem_star.1 hb) (mem_star.1 hb')]

set_option maxHeartbeats 1000000 in
theorem fibre_count (h : Str t) {F : Finset (Finset B)} (hF : Family (H t) F) :
    #{S : Finset R | Choice t S ∧ used t S = F} = ∏ b ∈ rest F, #(priv t b) := by
  rw [← card_pi]
  symm
  have pv : ∀ {b r}, r ∈ priv t b → r ∈ t b ∧ star t r = {b} := fun hr => by simpa [priv] using hr
  let A : Finset R := {r | 2 ≤ #(star t r) ∧ star t r ∈ F}
  have mA : ∀ r, r ∈ A ↔ 2 ≤ #(star t r) ∧ star t r ∈ F := fun r => by simp [A]
  have mr : ∀ b, b ∈ rest F ↔ ∀ C ∈ F, b ∉ C := fun b => by simp [rest]
  let J : ((b : B) → b ∈ rest F → R) → Finset R := fun g => A ∪ (rest F).attach.image fun b => g b.1 b.2
  have mJ : ∀ g r, r ∈ J g ↔ r ∈ A ∨ ∃ b, ∃ hb : b ∈ rest F, g b hb = r := fun g r => by simp [J]
  have at_rest : ∀ g ∈ (rest F).pi (priv t), ∀ r ∈ J g, ∀ b, ∀ hb : b ∈ rest F, r ∈ t b → r = g b hb := by
    intro g hg r hr b hb rb
    rcases (mJ g r).1 hr with k | ⟨c, hc, rfl⟩
    · exact absurd (mem_star.2 rb) ((mr b).1 hb _ ((mA r).1 k).2)
    · have := mem_star.2 rb; rw [(pv (mem_pi.1 hg c hc)).2, mem_singleton] at this; subst this; rfl
  refine card_bij (fun g _ => J g) (fun g hg => ?_) (fun g hg g' hg' e => ?_) (fun S hS => ?_)
  · rw [mem_filter]
    refine ⟨mem_univ _, fun b => ?_, ?_⟩
    · by_cases hb : b ∈ rest F
      · refine card_eq_one.2 ⟨g b hb, ?_⟩
        ext r; rw [mem_inter, mem_singleton]
        exact ⟨fun k => at_rest g hg r k.1 b hb k.2, fun e => by rw [e]; exact ⟨(mJ g _).2 (Or.inr ⟨b, hb, rfl⟩), (pv (mem_pi.1 hg b hb)).1⟩⟩
      · rw [mr] at hb; push Not at hb
        obtain ⟨C, hC, bC⟩ := hb
        obtain ⟨r, c2, rfl⟩ := (big_iff h C).1 (hF.1 C hC)
        refine card_eq_one.2 ⟨r, ?_⟩
        ext s; rw [mem_inter, mem_singleton]
        refine ⟨fun ⟨k, sb⟩ => ?_, fun e => by rw [e]; exact ⟨(mJ g r).2 (Or.inl ((mA r).2 ⟨c2, hC⟩)), mem_star.1 bC⟩⟩
        rcases (mJ g s).1 k with k | ⟨c, hc, rfl⟩
        · refine star_inj h ((mA s).1 k).1 ?_
          by_contra n; exact disjoint_left.1 (hF.2 _ ((mA s).1 k).2 _ hC n) (mem_star.2 sb) bC
        · have := mem_star.2 sb; rw [(pv (mem_pi.1 hg c hc)).2, mem_singleton] at this; subst this
          exact absurd bC ((mr _).1 hc _ hC)
    · ext C; unfold used; rw [mem_image]
      constructor
      · rintro ⟨r, hr, rfl⟩
        rw [mem_filter] at hr
        rcases (mJ g r).1 hr.1 with k | ⟨c, hc, rfl⟩
        · exact ((mA r).1 k).2
        · have := hr.2; rw [(pv (mem_pi.1 hg c hc)).2, card_singleton] at this; omega
      · intro hC
        obtain ⟨r, c2, rfl⟩ := (big_iff h C).1 (hF.1 C hC)
        exact ⟨r, mem_filter.2 ⟨(mJ g r).2 (Or.inl ((mA r).2 ⟨c2, hC⟩)), c2⟩, rfl⟩
  · funext b hb
    have e : J g = J g' := e
    exact at_rest g' hg' _ (e ▸ (mJ g _).2 (Or.inr ⟨b, hb, rfl⟩)) b hb (pv (mem_pi.1 hg b hb)).1
  · obtain ⟨-, c, rfl⟩ := mem_filter.1 hS
    have ex : ∀ b, ∃ r, r ∈ S ∧ r ∈ t b := fun b => by
      obtain ⟨r, hr⟩ := card_eq_one.1 (c b)
      exact ⟨r, mem_inter.1 (hr ▸ mem_singleton_self r)⟩
    choose g g1 g2 using ex
    have ns : ∀ b ∈ rest (used t S), ∀ r ∈ S, r ∈ t b → ¬2 ≤ #(star t r) := fun b hb r hr rb k =>
      (mr b).1 hb _ (mem_image.2 ⟨r, mem_filter.2 ⟨hr, k⟩, rfl⟩) (mem_star.2 rb)
    refine ⟨fun b _ => g b, mem_pi.2 fun b hb => ?_, ?_⟩
    · rw [priv_eq h]; exact mem_filter.2 ⟨g2 b, ns b hb _ (g1 b) (g2 b)⟩
    · refine Finset.ext fun r => ?_
      have q := mJ (fun b _ => g b) r
      refine q.trans ?_
      clear q
      constructor
      · rintro (k | ⟨b, -, rfl⟩)
        · obtain ⟨c2, k⟩ := (mA r).1 k
          obtain ⟨s, hs, e⟩ := mem_image.1 k
          rw [← star_inj h (mem_filter.1 hs).2 e]; exact (mem_filter.1 hs).1
        · exact g1 b
      · intro hr
        by_cases k : 2 ≤ #(star t r)
        · exact Or.inl ((mA r).2 ⟨k, mem_image.2 ⟨r, mem_filter.2 ⟨hr, k⟩, rfl⟩⟩)
        · obtain ⟨b, rb⟩ := h.cover r
          refine Or.inr ⟨b, (mr b).2 fun C hC bC => ?_, choice_uniq c (g1 b) hr (g2 b) rb⟩
          obtain ⟨s, hs, rfl⟩ := mem_image.1 hC
          rw [choice_uniq c hr (mem_filter.1 hs).1 rb (mem_star.1 bC)] at k
          exact k (mem_filter.1 hs).2

/-- **The number of colourings of the bases alone**, from the graph: over all families of pairwise disjoint maximal cliques with at least two bases, the product of the numbers of private
rays of the bases left uncovered.  (`priv_card` gives these numbers from the graph.) -/
theorem count (h : Str t) : #{S : Finset R | Choice t S} = ∑ F : Finset (Finset B) with Family (H t) F, ∏ b ∈ rest F, #(priv t b) := by
  rw [card_eq_sum_card_fiberwise (f := used t) (t := ({F : Finset (Finset B) | Family (H t) F} : Finset _))
    (fun S hS => by simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢; exact used_family h hS)]
  refine sum_congr rfl fun F hF => ?_
  rw [filter_filter]; exact fibre_count h (mem_filter.1 hF).2

end BasisGraph
