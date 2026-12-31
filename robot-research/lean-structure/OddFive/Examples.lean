import OddFive.Uses
import SplitSlots.Examples

/-!
# Controls

* `met`: the hypotheses of `odd_cycle` can be met: eleven rays with whole coordinates, five bases, exactly three full contexts, two binary ones, an odd cycle through five contexts.
* `size_needed`: without the bounds on the numbers of contexts the theorem is false for real rays: the 15 bases of Conway and Kochen that miss the ray (0,1,-1) contain an odd cycle, but the ray is forced to 0
  (eight full, seven binary contexts).
-/

open scoped InnerProductSpace
open TriangleRules Exchange.Examples TwoAverages.Examples SplitSlots
open SevenStarts (perpGraph)

namespace OddFive.Examples

/-- `x, a, b, c, d, e, u, v, w` of the text, then the third rays of the bases of `a, b` and of `c, d`. -/
def y : Fin 11 → ℤ × ℤ × ℤ :=
  ![(0, 0, 1), (-2, -4, 5), (1, 2, 2), (2, 1, -2), (4, 2, 5), (-5, 5, 2), (2, -2, 1), (-7, -11, 10), (11, 7, 10), (2, -1, 0), (1, -2, 0)]

/-- `ab`, `bcu`, `cd`, `dev`, `eaw`. -/
def bs : Fin 5 → Finset (Fin 11) := ![{1, 2, 9}, {2, 3, 6}, {3, 4, 10}, {4, 5, 7}, {5, 1, 8}]

/-- The five joining rays. -/
def rs0 : Fin 5 → Fin 11 := ![1, 2, 3, 4, 5]
def rs : ZMod 5 → Fin 11 := rs0

theorem adj_iff {i j : Fin 11} : (perpGraph ℝ (ry y)).Adj i j ↔ i ≠ j ∧ dot (y i) (y j) = 0 := TwoAverages.Examples.adj y

instance : DecidableRel (perpGraph ℝ (ry y)).Adj := fun _ _ => decidable_of_iff _ adj_iff.symm

theorem misses : ∀ i, (0 : Fin 11) ∉ bs i := by decide

/-- All hypotheses of `odd_cycle` hold together. -/
theorem met : (∀ a, ry y a ≠ 0) ∧ (∀ a b, a ≠ b → ∀ r : ℝ, ry y b ≠ r • ry y a) ∧ (∀ i, (perpGraph ℝ (ry y)).IsNClique 3 (bs i)) ∧
    (fulls (perpGraph ℝ (ry y)) bs 0).encard = 3 ∧ (binaries (perpGraph ℝ (ry y)) bs 0).encard ≤ 6 ∧
    Ring (ctx (perpGraph ℝ (ry y)) bs 0) 5 (fun i : ZMod 5 => ⟨(show Fin 5 from i), misses i⟩) rs := by
  have R := rays_ok y (by decide +kernel) (by decide +kernel)
  have f1 : ∀ i : Fin 5, SplitSlots.Full (perpGraph ℝ (ry y)) 0 (bs i) ↔ i = 1 ∨ i = 3 ∨ i = 4 := by
    have : ∀ i : Fin 5, (∀ a ∈ bs i, ¬((0 : Fin 11) ≠ a ∧ dot (y 0) (y a) = 0)) ↔ i = 1 ∨ i = 3 ∨ i = 4 := by decide +kernel
    intro i; rw [← this i]; unfold SplitSlots.Full; simp only [adj_iff]
  refine ⟨R.ne_zero, fun a b h r => R.not_parallel a b h r, fun i => ⟨fun a ha b hb ne => ?_, ?_⟩, ?_, ?_, ⟨?_, by decide, fun i => ?_⟩⟩
  · have : ∀ i, ∀ a ∈ bs i, ∀ b ∈ bs i, a ≠ b → dot (y a) (y b) = 0 := by decide +kernel
    exact adj_iff.2 ⟨ne, this i a ha b hb ne⟩
  · exact (by decide : ∀ i, (bs i).card = 3) i
  · have e : fulls (perpGraph ℝ (ry y)) bs 0 = (({bs 1, bs 3, bs 4} : Finset (Finset (Fin 11))) : Set (Finset (Fin 11))) := by
      ext t
      simp only [fulls, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, h, i, rfl⟩
        rcases (f1 i).1 h with rfl | rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl)
        exacts [⟨misses _, (f1 _).2 (by simp), _, rfl⟩, ⟨misses _, (f1 _).2 (by simp), _, rfl⟩, ⟨misses _, (f1 _).2 (by simp), _, rfl⟩]
    rw [e, Set.encard_coe_eq_coe_finsetCard, show ({bs 1, bs 3, bs 4} : Finset (Finset (Fin 11))).card = 3 by decide]; rfl
  · have s : binaries (perpGraph ℝ (ry y)) bs 0 ⊆ Set.range bs := fun t ht => by obtain ⟨i, hi⟩ := ht.2.2; exact ⟨i, hi⟩
    refine (Set.encard_le_encard s).trans ?_
    rw [← Set.image_univ]
    refine (Set.encard_image_le _ _).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast (by norm_num : 5 ≤ 6)
  · intro i j h
    have mem : ∀ i : ZMod 5, ∀ a, a ∈ ctx (perpGraph ℝ (ry y)) bs 0 ⟨(show Fin 5 from i), misses i⟩ ↔ a ∈ bs i ∧ ¬((0 : Fin 11) ≠ a ∧ dot (y 0) (y a) = 0) := by
      intro i a; rw [← adj_iff]; rfl
    have k : ∀ i j : Fin 5, (∀ a, (a ∈ bs i ∧ ¬((0 : Fin 11) ≠ a ∧ dot (y 0) (y a) = 0)) ↔ (a ∈ bs j ∧ ¬((0 : Fin 11) ≠ a ∧ dot (y 0) (y a) = 0))) → i = j := by
      decide +kernel
    refine k i j fun a => ?_
    rw [← mem i a, ← mem j a]
    exact Set.ext_iff.1 h a
  · have k : ∀ i : Fin 5, (rs0 i ∈ bs i ∧ ¬((0 : Fin 11) ≠ rs0 i ∧ dot (y 0) (y (rs0 i)) = 0)) ∧
        (rs0 (i + 1) ∈ bs i ∧ ¬((0 : Fin 11) ≠ rs0 (i + 1) ∧ dot (y 0) (y (rs0 (i + 1))) = 0)) := by decide +kernel
    exact ⟨⟨(k i).1.1, fun h => (k i).1.2 (adj_iff.1 h)⟩, ⟨(k i).2.1, fun h => (k i).2.2 (adj_iff.1 h)⟩⟩

/-- A ray that is forced to 0 although a choice of slots avoids all contacts: there is an odd cycle. -/
theorem ring_of_forced {V : Type} {v : V → E} {x : V} {F : Finset (Finset V)} (h1 : Cutting.IsRays v) (h2 : ∀ t ∈ F, Exchange.IsBase v t ∧ x ∉ t)
    (h3 : Cutting.Forces v (F : Set (Finset V)) x) (h4 : ∃ f, AvoidsAll v x F (slotContact v) f) : (∀ t : F, (perpGraph ℝ v).IsNClique 3 t.1) ∧
    (∃ k c r, 1 < k ∧ Odd k ∧ Ring (ctx (perpGraph ℝ v) (fun t : F => t.1) x) k c r) ∧ ¬∃ S, ColouringAt (perpGraph ℝ v) (fun t : F => t.1) x S := by
  obtain ⟨f, f1, f2⟩ := h4
  have hT : ∀ t : F, (perpGraph ℝ v).IsNClique 3 t.1 := fun t => (h2 t.1 t.2).1
  have no : ¬∃ S, ColouringAt (perpGraph ℝ v) (fun t : F => t.1) x S := by
    rintro ⟨S, S1, S2, S3⟩
    obtain ⟨t, ht, hn⟩ := h3 S (fun a ha b hb ne h => S1 a ha b hb ⟨ne, h⟩) S2
    obtain ⟨a, ha, -⟩ := S3 ⟨t, ht⟩
    exact hn a ha.1 ha.2
  refine ⟨hT, ?_, no⟩
  by_contra hr
  refine no ((rays_split_at (by simp) h1.ne_zero h1.not_parallel le_rfl hT fun k k1 ho c r h => hr ⟨k, c, r, k1, ho, h⟩).2
    ⟨fun t => f t.1.1, fun t => ⟨(f1 _ t.1.2).1, fun h => (f1 _ t.1.2).2 h.2⟩, fun s t d h => f2 _ s.1.2 _ t.1.2 ⟨d, h.2⟩⟩)

/-- **Without bounds on the numbers of contexts the theorem is false**: real rays, an odd cycle, but the prescribed ray is forced to 0. -/
theorem size_needed : ∃ (V : Type) (v : V → E) (F : Finset (Finset V)) (x : V), (∀ a, v a ≠ 0) ∧ (∀ a b, a ≠ b → ∀ r : ℝ, v b ≠ r • v a) ∧
    F.card ≤ 15 ∧ (∀ t : F, (perpGraph ℝ v).IsNClique 3 t.1) ∧ (∃ k c r, 1 < k ∧ Odd k ∧ Ring (ctx (perpGraph ℝ v) (fun t : F => t.1) x) k c r) ∧
    ¬∃ S, ColouringAt (perpGraph ℝ v) (fun t : F => t.1) x S := by
  obtain ⟨h1, h2, h3, h4⟩ := SplitSlots.Examples.ck_prescribed
  exact ⟨_, _, _, _, h1.ne_zero, h1.not_parallel, List.toFinset_card_le _, ring_of_forced h1 h2 h3 h4⟩

end OddFive.Examples
