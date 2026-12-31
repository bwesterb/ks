import TwelveThroughThirty.Frame
import TwelveThroughThirty.Budget

/-!
# The numbers of a system with three centres

* `total_missed`: `2 U = 104 - 2 E - 2 M - ∑ (z + q)` over the centres (`U = 52 - E - M - e - j`, `e` extra pairs of centres, `j` pairs of centres in a
  common base): one identity for (1) of 056l and for section 1 of 056m;
* `budget`: the inequality (2) with the prices.
-/

open scoped InnerProductSpace
open Classical TriangleRules

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TwelveThroughThirty

open EndPrices
open TwoMoreLines (Covered11)
open EndpointCaps (Sh mem_Sh)
open ThreeLoose (numExtra)
open ManyMates (Flat11 Tri)
open TurnsHarmonic (lack)
open MarkedComparisons (mid weak pay)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem flat11 (S : Covered11 x) : Flat11 x := ⟨S.ks, S.flat, S.eleven⟩

/-- Exchange of the order: the numbers of shared rays in a symmetric relation. -/
theorem swap_shared (R : V → Finset V) (hR : ∀ u v, u ∈ R v ↔ v ∈ R u) (P : V → Prop) :
    ∑ v, ({u ∈ R v | P u} : Finset V).card = ∑ u with P u, (R u).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  have h1 : ∀ v, ∑ u ∈ R v, (if P u then 1 else 0) = ∑ u, if P u then (if v ∈ R u then 1 else 0) else 0 := fun v => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ R v)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun u => u ∉ R v) fun u hu => ?_, add_zero]
    · rw [show Finset.univ.filter (fun u => u ∈ R v) = R v by ext; simp]
      exact Finset.sum_congr rfl fun u hu => by rw [ite_eq_left ((hR u v).1 hu)]
    · rw [ite_eq_right fun h => (Finset.mem_filter.1 hu).2 ((hR u v).2 h)]; simp
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [Finset.sum_ite_mem]; simp
  · simp

theorem sum_bases (f : V → ℕ) : ∑ t ∈ bases 𝔾, ∑ v ∈ t, f v = ∑ v, numBases 𝔾 v * f v := by
  have h1 : ∀ t : Finset V, ∑ v ∈ t, f v = ∑ v, if v ∈ t then f v else 0 := fun t => by rw [Finset.sum_ite_mem]; simp
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl

theorem mem_partners {u v : V} : u ∈ partners 𝔾 v ↔ Partner 𝔾 v u := by simp [partners]

theorem mates_swap (u v : V) : u ∈ mates 𝔾 v ↔ v ∈ mates 𝔾 u := ⟨TwoMoreLines.mates_symm, TwoMoreLines.mates_symm⟩

section
variable (S : Covered11 x)
include S

theorem nb (v : V) : numBases 𝔾 v = 1 + if IsShared 𝔾 v then 1 else 0 := by
  rw [numBases_eq S.flat]; split_ifs <;> rfl

theorem kk_le_four {v : V} (h : IsShared 𝔾 v) : kk 𝔾 v ≤ 4 := (flat11 S).kk_centre h
theorem kk_le_five {v : V} (h : ¬IsShared 𝔾 v) : kk 𝔾 v ≤ 5 := (flat11 S).kk_private h
theorem kk_pair {v u : V} (h : Partner 𝔾 v u) : kk 𝔾 v + kk 𝔾 u ≤ 7 := by
  have := (flat11 S).pair h; omega

/-- **The number of missing contacts**, for any number of centres. -/
theorem total_missed_sum : ∑ t ∈ bases 𝔾, (missed 𝔾 t).card + 2 * numExtra 𝔾 + 2 * ∑ v ∈ Sh 𝔾, mm 𝔾 v + ∑ v ∈ Sh 𝔾, (zz 𝔾 v + qq 𝔾 v) =
    110 - 2 * (Sh 𝔾).card := by
  have h1 : ∑ t ∈ bases 𝔾, ((missed 𝔾 t).card + ∑ v ∈ t, kk 𝔾 v) = ∑ t ∈ bases 𝔾, (7 + ∑ v ∈ t, numBases 𝔾 v) :=
    Finset.sum_congr rfl fun t ht => missed_card S ht
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_bases, sum_bases, Finset.sum_const, S.eleven] at h1
  have sh : ∀ f : V → ℕ, ∑ v, (if IsShared 𝔾 v then 1 else 0) * f v = ∑ v ∈ Sh 𝔾, f v := fun f => by
    unfold Sh; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  have h2 : ∑ v, numBases 𝔾 v * kk 𝔾 v = ∑ v, kk 𝔾 v + ∑ v ∈ Sh 𝔾, kk 𝔾 v := by
    rw [← sh, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [nb S]; ring
  have h3 : ∑ v, numBases 𝔾 v * numBases 𝔾 v = ∑ v, numBases 𝔾 v + ∑ v ∈ Sh 𝔾, numBases 𝔾 v := by
    rw [← sh, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by nth_rewrite 1 [nb S]; ring
  have h4 : ∑ v, numBases 𝔾 v = 33 := by
    have := sum_bases (x := x) fun _ => 1
    simp only [mul_one] at this
    rw [← this, Finset.sum_congr rfl fun t ht => show ∑ v ∈ t, 1 = 3 by rw [← Finset.card_eq_sum_ones]; exact (mem_bases.1 ht).card_eq,
      Finset.sum_const, S.eleven]; rfl
  have h5 : ∑ v ∈ Sh 𝔾, numBases 𝔾 v = 2 * (Sh 𝔾).card := by
    rw [Finset.sum_const_nat fun v hv => by rw [nb S, ite_eq_left (mem_Sh.1 hv)], mul_comm]
  have h6 : ∑ v, kk 𝔾 v = ∑ v, zz 𝔾 v + ∑ v, mm 𝔾 v + ∑ v, qq 𝔾 v := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; rfl
  have h7 : ∑ v, zz 𝔾 v = 4 * (Sh 𝔾).card := by
    have := swap_shared (mates 𝔾) (fun u v => mates_swap u v) (IsShared 𝔾)
    refine this.trans ?_
    rw [show Finset.univ.filter (fun u => IsShared 𝔾 u) = Sh 𝔾 by unfold Sh; congr]
    rw [Finset.sum_const_nat fun v hv => by rw [card_mates S.square, nb S, ite_eq_left (mem_Sh.1 hv)], mul_comm]
  have h8 : ∑ v, qq 𝔾 v = ∑ v ∈ Sh 𝔾, mm 𝔾 v := by
    have := swap_shared (partners 𝔾) (fun u v => by rw [mem_partners, mem_partners]; exact ⟨partner_symm, partner_symm⟩) (IsShared 𝔾)
    refine this.trans ?_
    rw [show Finset.univ.filter (fun u => IsShared 𝔾 u) = Sh 𝔾 by unfold Sh; congr]; rfl
  have h9 : ∑ v, mm 𝔾 v = 2 * numExtra 𝔾 := sum_mm
  have h10 : ∑ v ∈ Sh 𝔾, kk 𝔾 v = ∑ v ∈ Sh 𝔾, mm 𝔾 v + ∑ v ∈ Sh 𝔾, (zz 𝔾 v + qq 𝔾 v) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by unfold kk; ring
  rw [h2, h3, h4, h5, h6, h7, h8, h9, h10, smul_eq_mul] at h1
  omega

end

namespace Centres
variable {a b d : V} (C : Centres x a b d)
include C

theorem Sh_eq : Sh 𝔾 = {a, b, d} := by ext u; rw [mem_Sh, C.shared]; simp

theorem sum_Sh {M : Type*} [AddCommMonoid M] (f : V → M) : ∑ v ∈ Sh 𝔾, f v = f a + (f b + f d) := by
  rw [C.Sh_eq, Finset.sum_insert (by simp [C.ab, C.ad]), Finset.sum_insert (by simp [C.bd]), Finset.sum_singleton]

theorem card_Sh : (Sh 𝔾).card = 3 := by rw [C.Sh_eq]; exact Finset.card_eq_three.2 ⟨a, b, d, C.ab, C.ad, C.bd, rfl⟩

theorem sa : IsShared 𝔾 a := (C.shared a).2 (by simp)
theorem sb : IsShared 𝔾 b := (C.shared b).2 (by simp)
theorem sd : IsShared 𝔾 d := (C.shared d).2 (by simp)

/-- **The number of missing contacts**: `2 U` as a sum over the bases. -/
theorem total_missed : ∑ t ∈ bases 𝔾, (missed 𝔾 t).card + 2 * numExtra 𝔾 + 2 * (mm 𝔾 a + (mm 𝔾 b + mm 𝔾 d)) +
    (zz 𝔾 a + qq 𝔾 a + (zz 𝔾 b + qq 𝔾 b + (zz 𝔾 d + qq 𝔾 d))) = 104 := by
  have := total_missed_sum C.covered
  rw [C.sum_Sh, C.sum_Sh, C.card_Sh] at this
  exact this

theorem numPrivate_eq : numPrivate 𝔾 = 27 := by
  obtain ⟨h1, h2⟩ := counts C.covered.flat
  rw [C.covered.eleven] at h2; have := C.rays; omega

theorem not_tri (h : ¬(Joined x a b ∧ Joined x a d ∧ Joined x b d)) (v : V) : ¬Tri x v := by
  rintro ⟨t, ht, -, hall⟩
  have h1 : t ⊆ {a, b, d} := fun u hu => by have := (C.shared u).1 (hall u hu); simpa using this
  have h2 : t = {a, b, d} := Finset.eq_of_subset_of_card_le h1 (by
    rw [(mem_bases.1 ht).card_eq]; exact Finset.card_le_three)
  exact h ⟨⟨t, ht, by simp [h2], by simp [h2]⟩, ⟨t, ht, by simp [h2], by simp [h2]⟩, ⟨t, ht, by simp [h2], by simp [h2]⟩⟩

theorem price_le {v : V} (hv : IsShared 𝔾 v) (ht : ¬Tri x v) (hz : zz 𝔾 v ≤ 2) : rT x v ≤ price (zz 𝔾 v) (mm 𝔾 v) (qq 𝔾 v) := by
  have hk := kk_le_four C.covered hv
  have hq := EndPrices.qq_le (G := 𝔾) v
  unfold rT capT ElevenThrough28.capW ManyMates.capV
  rw [ite_eq_right ht, ite_eq_right (show ¬zz 𝔾 v = 4 by omega)]
  unfold kk at *
  generalize zz 𝔾 v = z at *
  generalize mm 𝔾 v = m at *
  generalize qq 𝔾 v = q at *
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  interval_cases z <;> interval_cases m <;> interval_cases q <;> first
    | omega
    | (norm_num [ManyMates.capC, MarkedComparisons.capC, pay, price])

/-- **The inequality (2)**, with the exact term for pairs of centres with `k ≤ 2`. -/
theorem budget (h : ¬(Joined x a b ∧ Joined x a d ∧ Joined x b d)) (za : zz 𝔾 a ≤ 2) (zb : zz 𝔾 b ≤ 2) (zd : zz 𝔾 d ≤ 2) :
    (10 : ℤ) ^ 7 ≤ 8731435 + 73990 * ((numExtra 𝔾 : ℤ) - 33) + (price (zz 𝔾 a) (mm 𝔾 a) (qq 𝔾 a) + (price (zz 𝔾 b) (mm 𝔾 b) (qq 𝔾 b)
      + price (zz 𝔾 d) (mm 𝔾 d) (qq 𝔾 d))) - 7925 * (zz 𝔾 a + (zz 𝔾 b + zz 𝔾 d)) + 5720 * (((weak 𝔾).card.choose 2 : ℕ) : ℤ)
      - 88940 * (∑ v with ¬IsShared 𝔾 v, (2 - mm 𝔾 v) : ℕ) := by
  have h1 := total_count (flat11 C.covered) (ManyMates.localBounds' TwoMoreLines.privateRest) C.numPrivate_eq C.card_Sh
  have h2 := ManyMates.mid_le (flat11 C.covered)
  have nt := C.not_tri h
  rw [C.sum_Sh, C.sum_Sh] at h1
  have pa := C.price_le C.sa (nt a) za
  have pb := C.price_le C.sb (nt b) zb
  have pd := C.price_le C.sd (nt d) zd
  have h2' : ((mid 𝔾).card : ℝ) ≤ ((weak 𝔾).card.choose 2 : ℕ) := by exact_mod_cast h2
  have h3 : (lack 𝔾 : ℝ) = ((∑ v with ¬IsShared 𝔾 v, (2 - mm 𝔾 v) : ℕ) : ℝ) := by
    unfold TurnsHarmonic.lack
    push_cast; rfl
  rw [h3] at h1
  have : ((10 : ℤ) ^ 7 : ℝ) ≤ 8731435 + 73990 * ((numExtra 𝔾 : ℝ) - 33) + (price (zz 𝔾 a) (mm 𝔾 a) (qq 𝔾 a) + (price (zz 𝔾 b) (mm 𝔾 b) (qq 𝔾 b)
      + price (zz 𝔾 d) (mm 𝔾 d) (qq 𝔾 d))) - 7925 * (zz 𝔾 a + (zz 𝔾 b + zz 𝔾 d)) + 5720 * (((weak 𝔾).card.choose 2 : ℕ) : ℝ)
      - 88940 * ((∑ v with ¬IsShared 𝔾 v, (2 - mm 𝔾 v) : ℕ) : ℝ) := by
    push_cast at h1 ⊢
    linarith
  exact_mod_cast this

end Centres
/-- The number of the elements of `F` that are centres. -/
theorem Centres.count_shared {a b d : V} (C : Centres x a b d) (F : Finset V) :
    ({u ∈ F | IsShared 𝔾 u} : Finset V).card = (if a ∈ F then 1 else 0) + ((if b ∈ F then 1 else 0) + if d ∈ F then 1 else 0) := by
  have : ({u ∈ F | IsShared 𝔾 u} : Finset V) = ({a, b, d} : Finset V).filter fun u => u ∈ F := by
    ext u; simp only [Finset.mem_filter, C.shared, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [this, Finset.card_filter, Finset.sum_insert (by simp [C.ab, C.ad]), Finset.sum_insert (by simp [C.bd]), Finset.sum_singleton]

theorem Centres.weak_card {a b d : V} (C : Centres x a b d) :
    (MarkedComparisons.weak 𝔾).card = (if kk 𝔾 a ≤ 2 then 1 else 0) + ((if kk 𝔾 b ≤ 2 then 1 else 0) + if kk 𝔾 d ≤ 2 then 1 else 0) := by
  unfold MarkedComparisons.weak
  rw [Finset.card_filter, C.sum_Sh]

end TwelveThroughThirty
