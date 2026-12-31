import CompleteSeven.Main
import SevenAndThree.Examples

/-!
# Controls

1. `seven_alone`: a complete seven exists (21 real rays), and for it every one of the 24 colourings passes the test: the definitions can be met.
2. `degree_sharp`, `degree_needs`: the bound `d (d - 1) ≤ n - 1` is an equality for a triangle, and false for four vertices all joined (which have a four-cycle).
3. `dropping`: a test can succeed although a selected hidden ray is at a right angle to a selected old one: the hidden ray must then be dropped.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace CompleteSeven.Examples

theorem seven_alone : ∃ (x : Fin 21 → E) (e : Fin 7 → Fin 3 → Fin 21), RealRays x ∧ Exactly x e StrongLinks.full ∧ ∀ c, Test (orthGraph x) (rayOf e) (picked e (fullPal c)) ∅ ∅ ∅ := by
  obtain ⟨x, hx, he, s⟩ := SevenAndThree.Examples.exists_seven
  have no : ∀ v, ¬Outside (rayOf num) v := fun v o => o v (by unfold rayOf; exact (num_rayOf v).symm)
  refine ⟨x, num, hx, exactly_full hx he s, fun c => ?_⟩
  exact {
    assigned := fun v hv => absurd hv (Set.notMem_empty _)
    anchor_mem := fun v a => absurd a.1 (no v)
    ready := fun u v m => absurd m.1 (no u)
    hidden := fun v hv => absurd hv (Set.notMem_empty _)
    sub := subset_rfl
    independent := fun v hv => absurd hv (Set.notMem_empty _)
    triangle := fun u v w o => absurd o (no u)
    zero := fun v hv => absurd hv (Set.notMem_empty _)
    anchor := fun v a => absurd a.1 (no v)
    hit := fun u v m => absurd m.1 (no u)
    missed := fun u v m => absurd m.1 (no u) }

theorem degree_sharp : NoSquare (⊤ : SimpleGraph (Fin 3)) ∧ (∀ v : Fin 3, (univ.filter fun u => (⊤ : SimpleGraph (Fin 3)).Adj v u).card = 2) ∧ 2 * (2 - 1) = Fintype.card (Fin 3) - 1 := by
  refine ⟨?_, by decide, by decide⟩
  unfold NoSquare; decide

theorem degree_needs : (∀ v : Fin 4, (univ.filter fun u => (⊤ : SimpleGraph (Fin 4)).Adj v u).card = 3) ∧ ¬3 * (3 - 1) ≤ Fintype.card (Fin 4) - 1 := by decide

/-- 21 old vertices `0..20`, one outside vertex 21, joined to the old vertex 0 only. -/
def one : SimpleGraph (Fin 22) where
  Adj v w := (v = 21 ∧ w = 0) ∨ (v = 0 ∧ w = 21)
  symm := ⟨fun _ _ h => h.elim (fun k => Or.inr ⟨k.2, k.1⟩) fun k => Or.inl ⟨k.2, k.1⟩⟩
  loopless := ⟨fun v h => by rcases h with ⟨h, k⟩ | ⟨h, k⟩ <;> exact absurd (h.symm.trans k) (by decide)⟩

theorem dropping : ∃ (c D H I : Set (Fin 22)), Test one Fin.castSucc c D H I ∧ ¬Independent one (c ∪ I) := by
  have out : ∀ v : Fin 22, Outside (Fin.castSucc : Fin 21 → Fin 22) v → v = 21 := fun v o => by
    by_contra k; exact o (v.castPred k) (Fin.castSucc_castPred v k).symm
  have o21 : Outside (Fin.castSucc : Fin 21 → Fin 22) 21 := fun i => by revert i; decide
  have s21 : sup one Fin.castSucc 21 = {0} := by
    ext i
    rw [mem_sup', mem_singleton]
    constructor
    · rintro (⟨-, k⟩ | ⟨k, -⟩)
      · exact Fin.castSucc_injective _ k
      · exact absurd k (by decide)
    · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
  have nn : ∀ u v, Outside (Fin.castSucc : Fin 21 → Fin 22) u → Outside (Fin.castSucc : Fin 21 → Fin 22) v → ¬one.Adj u v := fun u v a b k => k.ne ((out u a).trans (out v b).symm)
  have na : ∀ v, ¬Anchor one Fin.castSucc v := fun v ⟨o, i, j, hi, hj, ij⟩ => by
    rw [out v o, s21, mem_singleton] at hi hj; exact ij.ne (by rw [hi, hj])
  refine ⟨{0}, {21}, {21}, {21}, ?_, fun k => k 0 (Or.inl rfl) 21 (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩)⟩
  exact {
    assigned := fun v hv => by rw [Set.mem_singleton_iff.1 hv]; exact o21
    anchor_mem := fun v a => absurd a (na v)
    ready := fun u v m => absurd m.2.2.1 (nn u v m.1 m.2.1)
    hidden := fun v hv => by
      rw [Set.mem_singleton_iff.1 hv]
      exact ⟨rfl, by rw [s21, card_singleton], fun ⟨o, u, w, ou, _, a, _⟩ => nn _ _ o ou a⟩
    sub := subset_rfl
    independent := fun v hv w hw a => a.ne ((Set.mem_singleton_iff.1 hv).trans (Set.mem_singleton_iff.1 hw).symm)
    triangle := fun u v w ou ov _ a => absurd a (nn u v ou ov)
    zero := fun v hv k => absurd hv k
    anchor := fun v a => absurd a (na v)
    hit := fun u v m => absurd m.2.2.1 (nn u v m.1 m.2.1)
    missed := fun u v m => absurd m.2.2.1 (nn u v m.1 m.2.1) }

end CompleteSeven.Examples
