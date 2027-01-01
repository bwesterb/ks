import EvenPatterns.Main
import Dodecahedral.Rank

/-!
# `SixCandidates` of `TwoPartitions` from complete lists (057zzas, section 1)

Two disjoint partitions of thirty real rays are an even family of twenty bases, so one of the four patterns.  It is not the dodecahedron: there a nonzero function on the bases with opposite values
at every two bases with a common ray does not exist.
-/

open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used EvenFamily mem_used)
open EvenBases.Dodecahedron (twenty face)
open TwoPartitions (IsPartition IsCopy SixCandidates)
open scoped symmDiff

set_option linter.constructorNameAsVariable false

namespace EvenPatterns

variable {V : Type} [DecidableEq V] {x : V → E} {P Q : Finset (Finset V)}

/-- **The dodecahedron does not consist of two partitions.** -/
theorem not_dodecahedral (hP : IsPartition (orthGraph x) P) (hQ : IsPartition (orthGraph x) Q) (d : Disjoint P Q) : ¬IntegralRank.IsDodecahedral (P ∪ Q) := by
  rintro ⟨f, inj, e⟩
  let b : Fin 20 → Finset V := fun k => (univ.image (face k)).image f
  have mb : ∀ k, b k ∈ P ∪ Q := fun k => by rw [e]; exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ k))
  let c : Fin 20 → ℝ := fun k => if b k ∈ P then 1 else -1
  have h : ∀ v, c (Dodecahedral.two v 0) + c (Dodecahedral.two v 1) = 0 := fun v => by
    have i0 : f v ∈ b (Dodecahedral.two v 0) := mem_image_of_mem f ((Dodecahedral.two_ok v _).2 (Or.inl rfl))
    have i1 : f v ∈ b (Dodecahedral.two v 1) := mem_image_of_mem f ((Dodecahedral.two_ok v _).2 (Or.inr rfl))
    -- only these two bases contain `f v`, and each partition has one of them
    have only : ∀ t ∈ P ∪ Q, f v ∈ t → t = b (Dodecahedral.two v 0) ∨ t = b (Dodecahedral.two v 1) := fun t ht hv => by
      rw [e] at ht
      obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
      obtain ⟨k, -, rfl⟩ := mem_image.1 hs
      obtain ⟨w, hw, q⟩ := mem_image.1 hv
      rw [inj q] at hw
      exact ((Dodecahedral.two_ok v k).1 hw).imp (fun k => by rw [k]) fun k => by rw [k]
    obtain ⟨p, ⟨p1, p2⟩, p3⟩ := hP.once (f v)
    obtain ⟨q, ⟨q1, q2⟩, q3⟩ := hQ.once (f v)
    have pq : p ≠ q := fun k => disjoint_left.1 d p1 (k ▸ q1)
    have nP : q ∉ P := fun k => disjoint_left.1 d k q1
    simp only [c]
    rcases only p (mem_union_left _ p1) p2 with a | a <;> rcases only q (mem_union_right _ q1) q2 with a' | a'
    · exact absurd (a.trans a'.symm) pq
    · rw [← a, ← a', ite_eq_left p1, ite_eq_right nP]; norm_num
    · rw [← a, ← a', ite_eq_left p1, ite_eq_right nP]; norm_num
    · exact absurd (a.trans a'.symm) pq
  have z := h 4
  rw [Dodecahedral.dependence h, Dodecahedral.dependence h (Dodecahedral.two 4 1)] at z
  have c0 : c 0 = 0 := by
    have o := Dodecahedral.odd_edge
    have : ∀ m n : ℕ, (m + n) % 2 = 0 → (-1 : ℝ) ^ m = (-1) ^ n := fun m n k => by
      rcases Nat.even_or_odd m with a | a <;> rcases Nat.even_or_odd n with b | b
      · rw [a.neg_one_pow, b.neg_one_pow]
      · have := a.add_odd b; rw [Nat.odd_iff] at this; omega
      · have := a.add_even b; rw [Nat.odd_iff] at this; omega
      · rw [a.neg_one_pow, b.neg_one_pow]
    rw [this _ _ o, ← two_mul] at z
    exact (mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_left two_ne_zero)).resolve_left (pow_ne_zero _ (by norm_num))
  simp only [c] at c0
  split_ifs at c0 <;> norm_num at c0

/-- **`SixCandidates`, now from complete lists.** -/
theorem sixCandidates {L : Six} (R : Refuted L) (l : Lists L) : SixCandidates := fun V _ _ x P Q hx n hP hQ d => by
  have cP := TwoPartitions.IsPartition.card hP; have cQ := TwoPartitions.IsPartition.card hQ
  have ne : P ≠ Q := fun e => by
    obtain ⟨t, ht⟩ := card_pos.1 (by omega : 0 < P.card); exact disjoint_left.1 d ht (e ▸ ht)
  have h := TwoPartitions.even_of hP hQ ne
  rw [show P ∆ Q = P ∪ Q from d.symmDiff_eq_sup] at h
  have two : ∀ v ∈ used (P ∪ Q), mult (P ∪ Q) v = 2 := fun v _ => by
    have one : ∀ {R : Finset (Finset V)}, IsPartition (orthGraph x) R → mult R v = 1 := fun {R} hR => by
      obtain ⟨t, h1, h2⟩ := hR.once v
      exact card_eq_one.2 ⟨t, by ext s; rw [mem_filter, mem_singleton]; exact ⟨fun k => h2 s k, fun k => k ▸ h1⟩⟩
    have := EvenBases.mult_union P Q v
    rw [disjoint_iff_inter_eq_empty.1 d, one hP, one hQ] at this
    simpa [mult] using this
  rcases fourAtThirty R l V x (P ∪ Q) hx h (by rw [card_union_of_disjoint d]; omega) two with ⟨k, f, inj, e⟩ | k
  · have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, by rw [n, Fintype.card_fin]⟩
    exact ⟨_, Equiv.ofBijective f bij, e⟩
  · exact absurd k (not_dodecahedral hP hQ d)

/-- **057zzas, the theorem**: exactly the three patterns. -/
theorem threePatterns {L : Six} (R : Refuted L) (l : Lists L) : TwoPartitions.ThreePatterns := TwoPartitions.threePatterns (sixCandidates R l)

end EvenPatterns
