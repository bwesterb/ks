import FourLoose.Canon
import FourLoose.Statement

/-!
# What a failure needs (section 4)

Both claims of section 4, from the 16 patterns of `Canon.lean`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FourLoose

open Classical

/-- The slot with the number `p`. -/
def slot (p : ℕ) : Fin 4 × Fin 3 := (⟨p / 3 % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨p % 3, Nat.mod_lt _ (by norm_num)⟩)

lemma slot_inj {p q : ℕ} (hp : p < 12) (hq : q < 12) (h : slot p = slot q) : p = q := by
  simp only [slot, Prod.mk.injEq, Fin.mk.injEq] at h; omega

lemma slot_base {p q : ℕ} (hp : p < 12) (hq : q < 12) : (slot p).1 = (slot q).1 ↔ p / 3 = q / 3 := by
  simp only [slot, Fin.mk.injEq]; omega

/-- The rays of four bases with one number. -/
def flat (y : Fin 4 → Fin 3 → E) (p : ℕ) : E := y (slot p).1 (slot p).2

lemma flat_four {y : Fin 4 → Fin 3 → E} (y0 : ∀ a j, y a j ≠ 0) (yp : ∀ a j b k, (a, j) ≠ (b, k) → ∀ r : ℝ, y b k ≠ r • y a j)
    (yo : ∀ a j k, j ≠ k → ⟪y a j, y a k⟫_ℝ = 0) : Four (flat y) where
  ne p _ := y0 _ _
  np p hp q hq pq := yp _ _ _ _ fun e => pq (slot_inj hp hq e)
  on p hp q hq pq h := by
    have b := (slot_base hp hq).2 h
    have : (slot p).2 ≠ (slot q).2 := fun e => pq (slot_inj hp hq (Prod.ext b e))
    unfold flat; rw [b]; exact yo _ _ _ this

/-- No choice of one slot per base avoids `f` and all right angles. -/
def Stuck (y : Fin 4 → Fin 3 → E) (f : Finset (Fin 4 × Fin 3)) : Prop :=
  ∀ c : Fin 4 → Fin 3, (∃ a, (a, c a) ∈ f) ∨ ∃ a b, a ≠ b ∧ ⟪y a (c a), y b (c b)⟫_ℝ = 0

lemma flat_fail {y : Fin 4 → Fin 3 → E} {f : Finset (Fin 4 × Fin 3)} (h : Stuck y f) : Fail (flat y) fun p => slot p ∈ f := by
  intro a ha b hb c hc d hd
  have s0 : slot a = (0, ⟨a, ha⟩) := by refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp [slot] <;> omega
  have s1 : slot (3 + b) = (1, ⟨b, hb⟩) := by refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp [slot] <;> omega
  have s2 : slot (6 + c) = (2, ⟨c, hc⟩) := by refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp [slot] <;> omega
  have s3 : slot (9 + d) = (3, ⟨d, hd⟩) := by refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp [slot] <;> omega
  let C : Fin 4 → Fin 3 := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩]
  have all : ∀ i : Fin 4, ∃ p ∈ [a, 3 + b, 6 + c, 9 + d], slot p = (i, C i) ∧ p / 3 = i.1 := by
    intro i
    fin_cases i
    · exact ⟨a, by simp, s0, by simp; omega⟩
    · exact ⟨3 + b, by simp, s1, by simp; omega⟩
    · exact ⟨6 + c, by simp, s2, by simp; omega⟩
    · exact ⟨9 + d, by simp, s3, by simp; omega⟩
  rcases h C with ⟨i, hi⟩ | ⟨i, j, ij, o⟩
  · obtain ⟨p, hp, e, -⟩ := all i
    rw [← e] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    obtain ⟨p, hp, e, lp⟩ := all i
    obtain ⟨q, hq, e', lq⟩ := all j
    have o' : ⟪flat y p, flat y q⟫_ℝ = 0 := by unfold flat; rw [e, e']; exact o
    rcases lt_or_gt_of_ne ij with h | h
    · exact ⟨p, hp, q, hq, by rw [lp, lq]; exact h, o'⟩
    · exact ⟨q, hq, p, hp, by rw [lp, lq]; exact h, by rw [real_inner_comm]; exact o'⟩

/-- The slots of a mask. -/
def bits (m : ℕ) : List ℕ := (List.range 12).filter fun p => Nat.testBit m p

/-- All in one base? -/
def oneBase (m : ℕ) : Bool := (bits m).all fun p => (bits m).all fun q => Nat.beq (p / 3) (q / 3)

lemma blocks_need : ∀ k < 16, ∀ m ∈ block k, 3 ≤ (bits m).length ∧ ∃ p ∈ bits m, ∃ q ∈ bits m, p ≠ q ∧ p / 3 = q / 3 := by
  have : (List.range 16).all (fun k => (block k).all fun m => decide (3 ≤ (bits m).length ∧ ∃ p ∈ bits m, ∃ q ∈ bits m, p ≠ q ∧ p / 3 = q / 3)) = true := by
    decide +kernel
  intro k hk m hm
  exact of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 this k (List.mem_range.2 hk)) m hm)

lemma blocks_split : ∀ k < 16, ∀ m ∈ block k, ∀ m' ∈ block k, (bits m).length = 3 → (bits m').length = 3 → oneBase m = false → oneBase m' = false → m = m' := by
  have : (List.range 16).all (fun k => (block k).all fun m => (block k).all fun m' =>
      !(Nat.beq (bits m).length 3 && Nat.beq (bits m').length 3 && !oneBase m && !oneBase m') || Nat.beq m m') = true := by decide +kernel
  intro k hk m hm m' hm' h1 h2 h3 h4
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 this k (List.mem_range.2 hk)) m hm) m' hm'
  rw [h1, h2, h3, h4] at this
  exact beqT.1 (by simpa using this)

/-- The slots of `m` after renumbering. -/
noncomputable def img (g : ℕ → ℕ) (m : ℕ) : Finset (Fin 4 × Fin 3) := (bits m).toFinset.image fun p => slot (g p)

lemma img_card {g : ℕ → ℕ} (hg : Good g) (m : ℕ) : (img g m).card = (bits m).length := by
  unfold img
  rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup (by unfold bits; exact List.nodup_range.filter _)]
  intro p hp q hq e
  simp only [bits, List.coe_toFinset, List.mem_filter, List.mem_range, Set.mem_setOf_eq] at hp hq
  exact ((hg p hp.1).2 q hq.1).1 (slot_inj (hg p hp.1).1 (hg q hq.1).1 e)

lemma img_sub {g : ℕ → ℕ} {m : ℕ} {f : Finset (Fin 4 × Fin 3)} (h : ∀ p, Nat.testBit m p = true → slot (g p) ∈ f) : img g m ⊆ f := by
  intro s hs
  simp only [img, bits, Finset.mem_image, List.mem_toFinset, List.mem_filter] at hs
  obtain ⟨p, hp, rfl⟩ := hs
  exact h p hp.2

/-- **Section 4, the first claim.** -/
theorem failure_needs : FailureNeeds := by
  intro y y0 yp yo f h
  obtain ⟨g, k, hg, hk, hB⟩ := fail_block (flat_four y0 yp yo)
  obtain ⟨m, hm, hf⟩ := hB _ (flat_fail (f := f) h)
  obtain ⟨n3, p, hp, q, hq, pq, b⟩ := blocks_need k hk m hm
  refine ⟨by rw [← img_card hg] at n3; exact n3.trans (Finset.card_le_card (img_sub hf)), (slot (g p)).1, ?_⟩
  simp only [bits, List.mem_filter, List.mem_range] at hp hq
  have e : (slot (g q)).1 = (slot (g p)).1 := (slot_base (hg q hq.1).1 (hg p hp.1).1).2 (((hg q hq.1).2 p hp.1).2.1 b.symm)
  have n : slot (g p) ≠ slot (g q) := fun h => pq (((hg p hp.1).2 q hq.1).1 (slot_inj (hg p hp.1).1 (hg q hq.1).1 h))
  rw [← Finset.card_pair n]
  refine Finset.card_le_card fun s hs => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact Finset.mem_filter.2 ⟨hf p hp.2, rfl⟩
  · exact Finset.mem_filter.2 ⟨hf q hq.2, e⟩

/-- **Section 4, the split 2 + 1.** -/
theorem split_same : SplitSame := by
  intro y y0 yp yo f f' h
  obtain ⟨g, k, hg, hk, hB⟩ := fail_block (flat_four y0 yp yo)
  have one : ∀ f₁ ∈ [f, f'], ∃ m ∈ block k, img g m = f₁ ∧ (bits m).length = 3 ∧ oneBase m = false := by
    intro f₁ hf
    obtain ⟨h1, a, b, ab, h2, h3, h4⟩ := h f₁ hf
    clear hf h
    obtain ⟨m, hm, hs⟩ := hB _ (flat_fail (f := f₁) h1)
    have n3 := (blocks_need k hk m hm).1
    have s := img_sub hs
    have e : img g m = f₁ := Finset.eq_of_subset_of_card_le s (by rw [img_card hg, h4]; exact n3)
    have l : (bits m).length = 3 := by rw [← img_card hg, e, h4]
    refine ⟨m, hm, e, l, ?_⟩
    rw [← Bool.not_eq_true]
    intro o
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (by omega : 0 < (f₁.filter fun p => p.1 = a).card)
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (f₁.filter fun p => p.1 = b).card)
    rw [Finset.mem_filter] at hs ht
    obtain ⟨hs, sa⟩ := hs; obtain ⟨ht, tb⟩ := ht
    rw [← e] at hs ht
    simp only [img, Finset.mem_image, List.mem_toFinset] at hs ht
    obtain ⟨p, hp, rfl⟩ := hs
    obtain ⟨q, hq, rfl⟩ := ht
    have b := beqT.1 (List.all_eq_true.1 (List.all_eq_true.1 o p hp) q hq)
    simp only [bits, List.mem_filter, List.mem_range] at hp hq
    exact ab (by rw [← sa, ← tb]; exact (slot_base (hg p hp.1).1 (hg q hq.1).1).2 (((hg p hp.1).2 q hq.1).2.1 b))
  obtain ⟨m, hm, e, l, o⟩ := one f (by simp)
  obtain ⟨m', hm', e', l', o'⟩ := one f' (by simp)
  rw [← e, ← e', blocks_split k hk m hm m' hm' l l' o o']

end FourLoose
