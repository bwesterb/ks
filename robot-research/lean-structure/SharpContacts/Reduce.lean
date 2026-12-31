import StrongLinks.Count
import SharpContacts.Statement

/-!
# 056bp40, section 1: reductions

READ THIS.  Nothing is assumed.  `average`: a bound for all lists with one base less gives `(T - 2) J ≤ T c`.  `matching`: if every eight has at most 25 pairs and the nine have 32, then the four missing pairs have
no common base.  `disjoint_pairs`: for disjoint bases `J = E`.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace SharpContacts

variable {V : Type} {x : V → E} {n : ℕ} {e : Fin (n + 1) → Fin 3 → V}

open Classical in
/-- Pairs without the base `k`. -/
theorem card_without (P : Fin (n + 1) → Fin (n + 1) → Prop) (k : Fin (n + 1)) :
    (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ P (k.succAbove p.1) (k.succAbove p.2)).card = ((univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2 ∧ P p.1 p.2).filter fun p => p.1 ≠ k ∧ p.2 ≠ k).card := by
  have inj := Fin.succAbove_right_injective (p := k)
  have mono := Fin.strictMono_succAbove k
  rw [← card_image_of_injective _ (Function.Injective.prodMap inj inj)]
  congr 1
  ext ⟨i, j⟩
  simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists, Prod.map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨lt, h⟩, rfl, rfl⟩; exact ⟨⟨mono lt, h⟩, Fin.succAbove_ne k a, Fin.succAbove_ne k b⟩
  · rintro ⟨⟨lt, h⟩, ik, jk⟩
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ik; obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq jk
    exact ⟨a, b, ⟨mono.lt_iff_lt.1 lt, h⟩, rfl, rfl⟩

open Classical in
theorem touching_without (k : Fin (n + 1)) : (touching x fun i => e (k.succAbove i)).card = ((touching x e).filter fun p => p.1 ≠ k ∧ p.2 ≠ k).card := by
  have := card_without (fun i j => ¬Marked x e i j) k
  unfold touching
  refine Eq.trans ?_ (this.trans ?_) <;> refine congrArg card (Finset.ext fun p => ?_) <;> simp only [mem_filter, mem_univ, true_and] <;> exact Iff.rfl

open Classical in
theorem marks_without (k : Fin (n + 1)) : (marks x fun i => e (k.succAbove i)).card = ((marks x e).filter fun p => p.1 ≠ k ∧ p.2 ≠ k).card := by
  have := card_without (fun i j => Marked x e i j) k
  unfold marks
  refine Eq.trans ?_ (this.trans ?_) <;> refine congrArg card (Finset.ext fun p => ?_) <;> simp only [mem_filter, mem_univ, true_and] <;> exact Iff.rfl

/-- **Each pair is counted `T - 2` times** in the lists without one base. -/
theorem sum_without : ∑ k, (touching x fun i => e (Fin.succAbove k i)).card = (n - 1) * (touching x e).card := by
  classical
  have c := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset (Fin (n + 1)))) (t := touching x e) fun k p => p.1 ≠ k ∧ p.2 ≠ k
  rw [sum_congr rfl fun k _ => touching_without (x := x) (e := e) k]
  refine c.trans ?_
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p hp => ?_
  have ne := (mem_touching.1 hp).1.ne
  have : (univ.filter fun k => p.1 ≠ k ∧ p.2 ≠ k) = (univ.erase p.1).erase p.2 := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]; exact ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩
  unfold bipartiteBelow
  rw [this, card_erase_of_mem (mem_erase.2 ⟨ne.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

/-- **The sum over deletions.** -/
theorem average {c : ℕ} (h : ∀ k : Fin (n + 1), (touching x fun i => e (k.succAbove i)).card ≤ c) : (n - 1) * (touching x e).card ≤ (n + 1) * c := by
  rw [← sum_without]
  refine (sum_le_card_nsmul _ _ c fun k _ => h k).trans ?_
  rw [card_univ, Fintype.card_fin, smul_eq_mul]

/-- **The four missing pairs are a matching.** -/
theorem matching {e : Fin 9 → Fin 3 → V} (h8 : ∀ k : Fin 9, (touching x fun i => e (k.succAbove i)).card ≤ 25) (h : (touching x e).card = 32) : Matching x e := by
  classical
  have s := marks_touching (x := x) (e := e)
  rw [h, show (univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2).card = 36 by decide] at s
  -- each base is in at most one missing pair
  have one : ∀ k : Fin 9, ((marks x e).filter fun p => ¬(p.1 ≠ k ∧ p.2 ≠ k)).card ≤ 1 := fun k => by
    have a := marks_touching (x := x) (e := fun i => e (k.succAbove i))
    rw [show (univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2).card = 28 by decide] at a
    have b := card_filter_add_card_filter_not (s := marks x e) fun p => p.1 ≠ k ∧ p.2 ≠ k
    have c : (marks x fun i => e (k.succAbove i)).card = ((marks x e).filter fun p => p.1 ≠ k ∧ p.2 ≠ k).card := by convert marks_without (x := x) (e := e) k
    have := h8 k
    omega
  intro p hp q hq pq
  have no : ∀ k, (p.1 = k ∨ p.2 = k) → (q.1 = k ∨ q.2 = k) → False := fun k h1 h2 =>
    pq (card_le_one.1 (one k) p (mem_filter.2 ⟨hp, by tauto⟩) q (mem_filter.2 ⟨hq, by tauto⟩))
  exact ⟨fun k => no _ (Or.inl rfl) (Or.inl k.symm), fun k => no _ (Or.inl rfl) (Or.inr k.symm), fun k => no _ (Or.inr rfl) (Or.inl k.symm), fun k => no _ (Or.inr rfl) (Or.inr k.symm)⟩

/-- **Disjoint bases**: different pairs have different contacts. -/
theorem disjoint_pairs {n : ℕ} {e : Fin n → Fin 3 → V} (h : Bases x e) (dis : ∀ i j a b, e i a = e j b → i = j) : (contacts x e).card = (touching x e).card := by
  classical
  refine le_antisymm h.contacts_le ?_
  obtain ⟨g, -, g2⟩ := h.source
  refine card_le_card_of_injOn g (fun p hp => mem_coe.2 (mem_contacts.2 ⟨p, g2 p hp⟩)) fun p hp q hq eq => ?_
  obtain ⟨l1, -, a, b, e1, -⟩ := g2 p hp
  obtain ⟨l2, -, a', b', e2, -⟩ := g2 q hq
  rw [eq, e2] at e1
  rcases Sym2.eq_iff.1 e1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact (Prod.ext (dis _ _ _ _ k1) (dis _ _ _ _ k2)).symm
  · have := dis _ _ _ _ k1; have := dis _ _ _ _ k2; omega

end SharpContacts
