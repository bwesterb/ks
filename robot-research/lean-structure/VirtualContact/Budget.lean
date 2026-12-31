import VirtualContact.Terminal
import PentagonCut.Main

/-!
# The budget of the pairs of bases

Two different bases without a common ray have at most one pair of rays, one in each, at a right angle; two bases with a common ray have none
outside that ray.  So the pairs of rays (equal, or at a right angle) own different pairs of bases: `budget`.
-/

open scoped InnerProductSpace

namespace VirtualContact

open Classical TriangleRules Exchange Cutting
open FlatBudget
open NoFourfold (Covered Shared through)
open ReflectedRepairs (ex)
open HighMultiplicity (mult zz mates mem_mates card_mates)

variable {V : Type} {T : Finset (Finset V)} {x : V → E}

/-- The ordered pairs of bases owned by `v, u`. -/
noncomputable def own (x : V → E) (T : Finset (Finset V)) (v u : V) : Finset (Finset V × Finset V) :=
  T.offDiag.filter fun p => v ∈ p.1 ∧ u ∈ p.2 ∧ (v = u ∨ (orthGraph x).Adj v u ∧ v ∉ p.2 ∧ u ∉ p.1)

/-- Four rays: two in each of two bases without common rays among them, joined crosswise. -/
lemma no_two_pairs (hx : IsRays x) {s t : Finset V} (hs : IsBase x s) (ht : IsBase x t) {v u v' u' : V} (vs : v ∈ s) (ut : u ∈ t) (vs' : v' ∈ s)
    (ut' : u' ∈ t) (hv : v ≠ v') (hu : u ≠ u') (us : u ∉ s) (us' : u' ∉ s) (h : ⟪x v, x u⟫_ℝ = 0) (h' : ⟪x v', x u'⟫_ℝ = 0) : False := by
  obtain ⟨y, y1, y2, e⟩ := TakeOver.third hs vs vs' hv
  have ys : y ∈ s := by rw [e]; simp
  have n0 := hx.ne_zero
  have uu : ⟪x u, x u'⟫_ℝ = 0 := (ht.isClique ut ut' hu).2
  have hvv := (hs.isClique vs vs' hv).2
  have fr := StarBases.norm_sq_frame (StarBases.norm_un (n0 v)) (StarBases.norm_un (n0 v')) (StarBases.norm_un (n0 y)) (StarBases.inner_un hvv)
    (StarBases.inner_un y1.2) (StarBases.inner_un y2.2) (x u) (x u')
  unfold StarBases.un at fr
  simp only [inner_smul_right] at fr
  have a1 : ⟪x u, x v⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  have a2 : ⟪x u', x v'⟫_ℝ = 0 := by rw [real_inner_comm]; exact h'
  rw [uu, a1, a2] at fr
  have ny := norm_ne_zero_iff.2 (n0 y)
  have : ⟪x u, x y⟫_ℝ = 0 ∨ ⟪x u', x y⟫_ℝ = 0 := by
    by_contra hn; push Not at hn
    refine absurd fr.symm ?_
    have := mul_ne_zero hn.1 hn.2
    have : ‖x y‖⁻¹ * ⟪x u, x y⟫_ℝ * (‖x y‖⁻¹ * ⟪x u', x y⟫_ℝ) = ‖x y‖⁻¹ * ‖x y‖⁻¹ * (⟪x u, x y⟫_ℝ * ⟪x u', x y⟫_ℝ) := by ring
    simp only [zero_mul, mul_zero, zero_add]
    rw [this]; positivity
  rcases this with h | h
  · exact y1.ne (SevenApart.separate hx hs us vs ys a1 h)
  · exact y2.ne (SevenApart.separate hx hs us' vs' ys a2 h)

lemma own_disjoint (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) {v u v' u' : V} {p : Finset V × Finset V} (h : p ∈ own x T v u) (h' : p ∈ own x T v' u') :
    v = v' ∧ u = u' := by
  obtain ⟨h0, a1, a2, a3⟩ := Finset.mem_filter.1 h
  obtain ⟨-, b1, b2, b3⟩ := Finset.mem_filter.1 h'
  obtain ⟨s1, s2, s3⟩ := Finset.mem_offDiag.1 h0
  have hs := hT _ s1
  have ht := hT _ s2
  have sep : ∀ {t}, IsBase x t → ∀ {w}, w ∉ t → ∀ {a b}, a ∈ t → b ∈ t → (orthGraph x).Adj w a → (orthGraph x).Adj w b → a = b :=
    fun ht _ hw _ _ ha hb h1 h2 => SevenApart.separate hx ht hw ha hb h1.2 h2.2
  -- a common ray and a pair of the second kind
  have mixed : ∀ {w v u : V}, w ∈ p.1 → w ∈ p.2 → v ∈ p.1 → u ∈ p.2 → (orthGraph x).Adj v u → v ∉ p.2 → u ∉ p.1 → False := fun {w v u} w1 w2 h1 h2 h3 h4 h5 => by
    have uw : (orthGraph x).Adj u w := ht.isClique h2 w2 (by rintro rfl; exact h5 w1)
    exact h4 (sep hs h5 h1 w1 h3.symm uw ▸ w2)
  rcases a3 with rfl | ⟨a3, a4, a5⟩ <;> rcases b3 with rfl | ⟨b3, b4, b5⟩
  · have : v = v' := by
      by_contra hne
      exact hne (SevenApart.triangle_share (SevenApart.noSquare hx) hs ht s3 a1 b1 a2 b2)
    exact ⟨this, this⟩
  · exact (mixed a1 a2 b1 b2 b3 b4 b5).elim
  · exact (mixed b1 b2 a1 a2 a3 a4 a5).elim
  · by_cases e1 : v = v'
    · subst e1; exact ⟨rfl, sep ht a4 a2 b2 a3 b3⟩
    · by_cases e2 : u = u'
      · subst e2; exact ⟨sep hs a5 a1 b1 a3.symm b3.symm, rfl⟩
      · exact (no_two_pairs hx hs ht a1 a2 b1 b2 e1 e2 a5 b5 a3.2 b3.2).elim

variable [Fintype V]

/-- **The budget**: `∑ (r (r - 1) + (2 r - 1) m) + ∑ (2 r - 3) z ≤ N (N - 1)`, the last sum over the rays in two or more bases. -/
theorem budget (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (hL : Linear T) :
    ∑ v, ((mult T v : ℤ) * (mult T v - 1) + (2 * mult T v - 1) * ex (orthGraph x) T v) + ∑ v with Shared T v, (2 * (mult T v : ℤ) - 3) * zz T v ≤
      T.card * (T.card - 1) := by
  set G := orthGraph x
  have tot : ∑ v, ∑ u, (own x T v u).card ≤ T.card * T.card - T.card := by
    rw [← Finset.offDiag_card, ← Finset.sum_product', ← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.2 fun q _ => Finset.filter_subset _ _)
    · intro q _ q' _ hne
      refine Finset.disjoint_left.2 fun p h1 h2 => hne ?_
      obtain ⟨a, b⟩ := own_disjoint hx hT h1 h2; exact Prod.ext a b
  have self : ∀ v, (mult T v : ℤ) * (mult T v - 1) ≤ (own x T v v).card := fun v => by
    have : (through T v).offDiag ⊆ own x T v v := fun p hp => by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hp
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨(mem_through.1 h1).1, (mem_through.1 h2).1, h3⟩, (mem_through.1 h1).2, (mem_through.1 h2).2, Or.inl rfl⟩
    have := Finset.card_le_card this
    rw [Finset.offDiag_card] at this
    have e : ((through T v).card * (through T v).card - (through T v).card : ℕ) = ((through T v).card : ℤ) * ((through T v).card - 1) := by
      rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
    unfold mult; rw [← e]; exact_mod_cast this
  have extr : ∀ v, ∀ u ∈ ext G T v, (mult T v : ℤ) + mult T u - 1 ≤ (own x T v u).card := fun v u hu => by
    obtain ⟨⟨h1, h2⟩, cv, cu⟩ := mem_ext.1 hu
    have : through T v ×ˢ through T u ⊆ own x T v u := fun p hp => by
      obtain ⟨a, b⟩ := Finset.mem_product.1 hp
      obtain ⟨a1, a2⟩ := mem_through.1 a
      obtain ⟨b1, b2⟩ := mem_through.1 b
      have k1 : v ∉ p.2 := fun h => h2 _ b1 h b2
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨a1, b1, fun e => k1 (e ▸ a2)⟩, a2, b2, Or.inr ⟨h1, k1, h2 _ a1 a2⟩⟩
    have := Finset.card_le_card this
    rw [Finset.card_product] at this
    have r1 : (1:ℤ) ≤ mult T v := by exact_mod_cast covered_iff.1 cv
    have r2 : (1:ℤ) ≤ mult T u := by exact_mod_cast covered_iff.1 cu
    have k : (mult T v : ℤ) * mult T u ≤ (own x T v u).card := by exact_mod_cast this
    nlinarith
  have mate : ∀ v, Shared T v → ∀ u ∈ mates T v, (mult T v : ℤ) + mult T u - 3 ≤ (own x T v u).card := fun v sv u hu => by
    obtain ⟨w, hw, wv, wu, huv, su⟩ := mem_mates.1 hu
    have : (through T v).erase w ×ˢ (through T u).erase w ⊆ own x T v u := fun p hp => by
      obtain ⟨a, b⟩ := Finset.mem_product.1 hp
      obtain ⟨a0, a⟩ := Finset.mem_erase.1 a
      obtain ⟨b0, b⟩ := Finset.mem_erase.1 b
      obtain ⟨a1, a2⟩ := mem_through.1 a
      obtain ⟨b1, b2⟩ := mem_through.1 b
      have k1 : v ∉ p.2 := fun h => b0 (hL.eq b1 hw huv b2 h wu wv)
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨a1, b1, fun e => k1 (e ▸ a2)⟩, a2, b2,
        Or.inr ⟨(hT w hw).isClique wv wu huv.symm, k1, fun h => a0 (hL.eq a1 hw huv h a2 wu wv)⟩⟩
    have := Finset.card_le_card this
    rw [Finset.card_product, Finset.card_erase_of_mem (mem_through.2 ⟨hw, wv⟩), Finset.card_erase_of_mem (mem_through.2 ⟨hw, wu⟩)] at this
    have r1 := NoFourfold.shared_iff.1 sv
    have r2 := NoFourfold.shared_iff.1 su
    unfold mult
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le r1
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le r2
    rw [hi, hj] at this ⊢
    have k : ((2 + i - 1 : ℕ) : ℤ) * (2 + j - 1 : ℕ) ≤ (own x T v u).card := by exact_mod_cast this
    rw [show 2 + i - 1 = i + 1 by omega, show 2 + j - 1 = j + 1 by omega] at k
    push_cast at k ⊢
    nlinarith [mul_nonneg (Int.natCast_nonneg i) (Int.natCast_nonneg j)]
  -- one ray
  have one : ∀ v, (mult T v : ℤ) * (mult T v - 1) + ∑ u ∈ ext G T v, ((mult T v : ℤ) + mult T u - 1) +
      (if Shared T v then ∑ u ∈ mates T v, ((mult T v : ℤ) + mult T u - 3) else 0) ≤ ∑ u, ((own x T v u).card : ℤ) := fun v => by
    have d1 : Disjoint ({v} : Finset V) (ext G T v) := Finset.disjoint_singleton_left.2 fun h => (mem_ext.1 h).1.1.ne rfl
    have d2 : Disjoint ({v} ∪ ext G T v) (mates T v) := Finset.disjoint_left.2 fun u h h' => by
      obtain ⟨w, hw, wv, wu, huv, -⟩ := mem_mates.1 h'
      rcases Finset.mem_union.1 h with h | h
      · exact huv (Finset.mem_singleton.1 h)
      · exact (mem_ext.1 h).1.2 w hw wv wu
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (({v} ∪ ext G T v) ∪ mates T v)) (f := fun u => ((own x T v u).card : ℤ))
      fun _ _ _ => Int.natCast_nonneg _
    rw [Finset.sum_union d2, Finset.sum_union d1, Finset.sum_singleton] at this
    have k1 := Finset.sum_le_sum (extr v)
    have k2 : (if Shared T v then ∑ u ∈ mates T v, ((mult T v : ℤ) + mult T u - 3) else 0) ≤ ∑ u ∈ mates T v, ((own x T v u).card : ℤ) := by
      split_ifs with h
      · exact Finset.sum_le_sum (mate v h)
      · exact Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    linarith [self v]
  have all := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => one v
  -- symmetry
  have s1 : ∑ v, ∑ u ∈ ext G T v, (mult T u : ℤ) = ∑ v, (mult T v : ℤ) * ex G T v := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun u => ext G T u) (fun v u => by
      simp only [Finset.mem_univ, true_and, and_true, mem_ext]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1.symm, fun t ht a b => h2 t ht b a⟩, h4, h3⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1.symm, fun t ht a b => h2 t ht b a⟩, h4, h3⟩⟩)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  have s2 : ∑ v with Shared T v, ∑ u ∈ mates T v, (mult T u : ℤ) = ∑ v with Shared T v, (mult T v : ℤ) * zz T v := by
    rw [Finset.sum_comm' (t' := Finset.univ.filter (Shared T)) (s' := fun u => mates T u) (fun v u => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_mates]
      exact ⟨fun ⟨h1, t, a, b, c, d, e⟩ => ⟨⟨t, a, c, b, d.symm, h1⟩, e⟩, fun ⟨⟨t, a, b, c, d, e⟩, h1⟩ => ⟨e, t, a, c, b, d.symm, h1⟩⟩)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_mates hL, mul_comm]
  have e1 : ∀ v, ∑ u ∈ ext G T v, ((mult T v : ℤ) + mult T u - 1) = (mult T v - 1) * ex G T v + ∑ u ∈ ext G T v, (mult T u : ℤ) := fun v => by
    have : ex G T v = (ext G T v).card := rfl
    rw [this, Finset.sum_congr rfl fun u _ => show (mult T v : ℤ) + mult T u - 1 = (mult T v - 1) + mult T u by ring, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have e2 : ∀ v, ∑ u ∈ mates T v, ((mult T v : ℤ) + mult T u - 3) = (mult T v - 3) * zz T v + ∑ u ∈ mates T v, (mult T u : ℤ) := fun v => by
    rw [← card_mates hL, Finset.sum_congr rfl fun u _ => show (mult T v : ℤ) + mult T u - 3 = (mult T v - 3) + mult T u by ring, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have tot' : ∑ v, ∑ u, ((own x T v u).card : ℤ) ≤ T.card * (T.card - 1) := by
    have e : ((T.card * T.card - T.card : ℕ) : ℤ) = T.card * (T.card - 1) := by rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
    rw [← e]; exact_mod_cast tot
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at all
  simp only [e1, e2] at all
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, s1, s2] at all
  have f1 : ∑ v, ((mult T v : ℤ) * (mult T v - 1) + (2 * mult T v - 1) * ex G T v) =
      ∑ v, (mult T v : ℤ) * (mult T v - 1) + (∑ v, ((mult T v : ℤ) - 1) * ex G T v + ∑ v, (mult T v : ℤ) * ex G T v) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  have f2 : ∑ v with Shared T v, (2 * (mult T v : ℤ) - 3) * zz T v =
      ∑ v with Shared T v, ((mult T v : ℤ) - 3) * zz T v + ∑ v with Shared T v, (mult T v : ℤ) * zz T v := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [f1, f2]; linarith

end VirtualContact
