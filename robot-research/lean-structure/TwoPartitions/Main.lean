import TwoPartitions.Sizes
import TwoPartitions.Place
import TwoPartitions.Exclude
import TwoPartitions.Counts
import EvenBases.Once

/-!
# The theorems of 057zzat and 057zzas

READ THIS.
* `fromNine`: `3m` real rays have two different partitions into bases if and only if `m ≥ 9`.  The part "at least nine" uses the search of 057zzam (`EvenBases.OnePattern`), the examples nothing.
* `threePatterns`: with the list of six candidates (`SixCandidates`) as hypothesis there are exactly three patterns for 30 rays.
-/

open scoped InnerProductSpace symmDiff
open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (EvenFamily mult used OnePattern)

namespace TwoPartitions

/-- **Size ten.** -/
theorem size_ten : ∃ x : Fin 30 → E, Exact x 10 (part 2 0) (part 2 1) := by
  obtain ⟨⟨c, -, -, -, x, h, -⟩, -⟩ := placements; exact ⟨x, h⟩

/-- All sizes from nine, with everything in `Exact`. -/
theorem exact_every (m : ℕ) (h : 9 ≤ m) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (x : V → E) (P Q : Finset (Finset V)), Exact x m P Q := by
  by_cases e : m = 10
  · subst e; obtain ⟨x, k⟩ := size_ten; exact ⟨_, inferInstance, inferInstance, x, _, _, k⟩
  · exact allSizes m (by omega)

/-- The bases in exactly one of two different partitions are an even family. -/
theorem even_of {V : Type} [DecidableEq V] {x : V → E} {P Q : Finset (Finset V)} (hP : IsPartition (orthGraph x) P) (hQ : IsPartition (orthGraph x) Q) (ne : P ≠ Q) : EvenFamily x (P ∆ Q) := by
  have one : ∀ {R : Finset (Finset V)}, IsPartition (orthGraph x) R → ∀ v, mult R v = 1 := fun {R} hR v => by
    obtain ⟨t, h1, h2⟩ := hR.once v
    refine card_eq_one.2 ⟨t, ?_⟩
    ext s; rw [mem_filter, mem_singleton]; exact ⟨fun k => h2 s k, fun k => k ▸ h1⟩
  refine ⟨nonempty_iff_ne_empty.2 fun e => ne (symmDiff_eq_bot.1 e), fun t ht => ?_, fun v => ?_⟩
  · rcases mem_symmDiff.1 ht with h | h
    · exact hP.base t h.1
    · exact hQ.base t h.1
  · have := EvenBases.mult_symm P Q v
    rw [one hP, one hQ] at this
    exact ⟨1 - mult (P ∩ Q) v, by omega⟩

/-- **057zzat.** -/
theorem fromNine (one : OnePattern) : FromNine := fun m => by
  constructor
  · rintro ⟨V, _, _, x, P, Q, hx, c, hP, hQ, ne⟩
    by_contra k
    have u := EvenBases.used_le (P ∆ Q)
    obtain ⟨f, inj, e⟩ := EvenBases.pattern29 one hx (by omega) (even_of hP hQ ne)
    have := EvenBases.card_used_pattern inj
    rw [← e] at this; omega
  · intro h
    obtain ⟨V, i1, i2, x, P, Q, k⟩ := exact_every m h
    refine ⟨V, i1, i2, x, P, Q, k.rays, k.card, k.first, k.second, fun e => ?_⟩
    obtain ⟨t, ht⟩ := card_pos.1 (by rw [k.sizes.1]; omega : 0 < P.card)
    exact disjoint_left.1 k.disjoint ht (e ▸ ht)

/-- The table of the text describes the three patterns: the base `i` of the first and the base `j` of the second partition have a common ray exactly if `j` is in the word `i`. -/
theorem lines_ok : ∀ n i j, (∃ a, lines n i a = j) ↔ ∃ a b, six (pattern n) 0 i a = six (pattern n) 1 j b := by decide +kernel

/-- **057zzas, the theorem.** -/
theorem threePatterns (six' : SixCandidates) : ThreePatterns := by
  refine ⟨fun V _ _ x P Q hx c hP hQ d => ?_, fun n => ?_, different⟩
  · obtain ⟨k, f, e⟩ := six' V x P Q hx c hP hQ d
    have no : ¬ (k = 0 ∨ k = 1 ∨ k = 3) := fun hk => by
      refine excluded k hk (x ∘ f) ⟨fun v => hx.1 _, fun v w vw => hx.2 _ _ (f.injective.ne vw)⟩ fun s i a b ab => ?_
      have m : (univ.image (six k s i)).image f ∈ P ∪ Q := by rw [e]; exact mem_image_of_mem _ (mem_all.2 ⟨s, i, rfl⟩)
      have cl : (orthGraph x).IsNClique 3 ((univ.image (six k s i)).image f) := (mem_union.1 m).elim (hP.base _) (hQ.base _)
      have inj : ∀ a b, f (six k s i a) = f (six k s i b) → a = b := fun a b q => by
        have := cl.card_eq; rw [image_image] at this
        exact card_image_iff.1 (this.trans (by simp : 3 = (univ : Finset (Fin 3)).card)) (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ b)) q
      exact (cl.isClique (mem_image_of_mem f (mem_image_of_mem _ (mem_univ a))) (mem_image_of_mem f (mem_image_of_mem _ (mem_univ b))) fun q => ab (inj a b q)).2
    have : ∃ n, pattern n = k := by revert no; clear * -; revert k; decide
    obtain ⟨n, rfl⟩ := this; exact ⟨n, f, e⟩
  · obtain ⟨⟨_, -, -, -, x, h, -⟩, ⟨_, -, -, -, y, h', -⟩, ⟨_, -, -, -, z, h'', -⟩⟩ := placements
    fin_cases n
    · exact ⟨x, h⟩
    · exact ⟨y, h'⟩
    · exact ⟨z, h''⟩

end TwoPartitions
