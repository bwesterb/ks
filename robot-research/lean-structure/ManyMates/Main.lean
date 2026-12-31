import ManyMates.Cases
import ManyMates.Local
import ManyMates.Plain

/-!
# The main theorems

* `extraPairs (H : LocalBounds) : ExtraPairs` (`Cases.lean`): the theorem of 040d from the local bounds of section 2.
* `complete : Complete`: the six incidence types and those of 042c are all; no hypotheses.
* `centreTable : CentreTable` (`Table.lean`): the table for the centres, by computation in the kernel; no hypotheses.
* `extraPairs_rest (H : PrivateRest) : ExtraPairs`: what remains are the rows of the private rays with two or more extra neighbours.
* `total_unconditional : Total`: at least 64 right angles on 29 rays and 65 on 30; no hypotheses.
* `lines_plain` (`Plain.lean`): the six lines without hypotheses, two of them as in the text, the others with one or two pairs less.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ManyMates

open EndPrices
open EndpointCaps (numWith Sh mem_Sh)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- With at most one base of two centres and none of three, no centre has two centre mates. -/
theorem mate_one (S : Flat11 x) (hw : (Sh 𝔾).card ≤ 4) (h3 : numWith 𝔾 3 = 0)
    (h : numWith 𝔾 2 ≤ 1 ∨ ¬∃ v, IsShared 𝔾 v ∧ zz 𝔾 v = 2) (v : V) (hv : IsShared 𝔾 v) : zz 𝔾 v ≤ 1 := by
  have h1 := zz_lt v hv
  have h2 : zz 𝔾 v ≠ 3 := fun h' => no_tri h3 v (tri_of_three S hv h')
  by_contra hn
  have hz : zz 𝔾 v = 2 := by omega
  rcases h with h | h
  · obtain ⟨a, b, hab, hav, hbv, sa, sb, -, -, -, -, za, zb⟩ := two_mates hz hv
    have hs := EndpointCaps.sum_zz S.sq S.flat
    have : ({v, a, b} : Finset V) ⊆ Sh 𝔾 := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact mem_Sh.2 (by assumption)
    have := Finset.sum_le_sum_of_subset (f := zz 𝔾) this
    rw [Finset.sum_insert (by simp [hav.symm, hbv.symm]), Finset.sum_pair hab] at this
    omega
  · exact h ⟨v, hv, hz⟩

/-- **The incidence types.** -/
theorem complete : Complete := by
  intro V _ x S
  obtain ⟨n1, n2⟩ := counts S.flat
  rw [S.eleven] at n2
  have hsh : numShared (orthGraph x) = (Sh (orthGraph x)).card := rfl
  have hs := EndpointCaps.sum_zz S.sq S.flat
  refine ⟨fun hV => ?_, fun hV => ?_⟩
  · have hw : (Sh (orthGraph x)).card = 4 := by omega
    have h3 := EndpointCaps.three_le S.sq hw
    have hc := EndpointCaps.centre_pairs S.sq hw
    rw [Finset.sum_add_distrib, hs] at hc
    by_cases h : numWith (orthGraph x) 3 = 1
    · left; omega
    · have h0 : numWith (orthGraph x) 3 = 0 := by omega
      by_cases h2 : numWith (orthGraph x) 2 = 3
      · right; left; exact ⟨h0, h2⟩
      · by_cases h4 : numWith (orthGraph x) 2 = 2 ∧ ∃ v, IsShared (orthGraph x) v ∧ zz (orthGraph x) v = 2
        · right; right; left; exact ⟨h0, h4⟩
        · right; right; right
          refine ⟨_, by omega, S.to_eleven (mate_one S hw.le h0 ?_)⟩
          by_cases h5 : numWith (orthGraph x) 2 = 2
          · exact Or.inr fun h6 => h4 ⟨h5, h6⟩
          · left; omega
  · have hw : (Sh (orthGraph x)).card = 3 := by omega
    have h4 : ∑ v ∈ Sh (orthGraph x), zz (orthGraph x) v ≤ (Sh (orthGraph x)).card * 2 :=
      Finset.sum_le_card_nsmul _ _ _ fun v hv => by have := zz_lt v (mem_Sh.1 hv); omega
    rw [hs, hw] at h4
    by_cases h : numWith (orthGraph x) 3 = 1
    · left; omega
    · have h0 : numWith (orthGraph x) 3 = 0 := by omega
      right
      by_cases h2 : numWith (orthGraph x) 2 = 2
      · left; exact ⟨h0, h2⟩
      · right
        have h3 : numWith (orthGraph x) 2 ≠ 3 := by
          intro h3
          -- three centres, any two in a base: they would form a base
          have hz : ∀ v ∈ Sh (orthGraph x), zz (orthGraph x) v = 2 := by
            have e : ∑ v ∈ Sh (orthGraph x), zz (orthGraph x) v = ∑ v ∈ Sh (orthGraph x), 2 := by
              rw [hs, Finset.sum_const, hw, h3, h0]; rfl
            exact (Finset.sum_eq_sum_iff_of_le fun v hv => by have := zz_lt v (mem_Sh.1 hv); omega).1 e
          obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (Sh (orthGraph x)).card)
          have sv := mem_Sh.1 hv
          obtain ⟨a, b, hab, hav, hbv, sa, sb, va, vb, -⟩ := two_mates (hz v hv) sv
          obtain ⟨c, d, hcd, hca, hda, sc, sd, ac, ad, -⟩ := two_mates (hz a (mem_Sh.2 sa)) sa
          have e : ({v, a, b} : Finset V) = Sh (orthGraph x) := by
            refine Finset.eq_of_subset_of_card_le ?_ (by
              rw [hw, Finset.card_eq_three.2 ⟨v, a, b, hav.symm, hbv.symm, hab, rfl⟩])
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> exact mem_Sh.2 (by assumption)
          have ab : (orthGraph x).Adj a b := by
            have mc := mem_Sh.2 sc
            have md := mem_Sh.2 sd
            rw [← e] at mc md
            simp only [Finset.mem_insert, Finset.mem_singleton] at mc md
            rcases mc with rfl | rfl | rfl
            · rcases md with rfl | rfl | rfl
              exacts [absurd rfl hcd, absurd rfl hda, ad]
            · exact absurd rfl hca
            · exact ac
          have := EndpointCaps.triangle_three va vb ab sv sa sb
          omega
        exact ⟨_, by omega, S.to_eleven (mate_one S (by omega) h0 (by left; omega))⟩

/-- The right angles are those of the bases, three each, and the extra ones. -/
theorem edges (S : Flat11 x) : (𝔾).edgeFinset.card = 33 + numExtra 𝔾 := by
  have h1 := (𝔾).sum_degrees_eq_twice_card_edges
  have h2 : ∀ v, (𝔾).degree v = 2 * numBases 𝔾 v + mm 𝔾 v := by
    intro v
    rw [← card_mates S.sq, ← SimpleGraph.card_neighborFinset_eq_degree, mates, mm, partners]
    have := Finset.card_filter_add_card_filter_not (s := (𝔾).neighborFinset v) (fun u => Partner 𝔾 v u)
    rw [← this, add_comm]
    congr 1 <;> congr 1 <;> ext u <;> simp
    exact fun h => h.1
  obtain ⟨n1, n2⟩ := counts S.flat
  rw [S.eleven] at n2
  have h4 : ∑ u, numBases 𝔾 u = Fintype.card V + numShared 𝔾 := by
    have : ∀ u ∈ (Finset.univ : Finset V), numBases 𝔾 u = 1 + if IsShared 𝔾 u then 1 else 0 :=
      fun u _ => by rw [numBases_eq S.flat]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.card_filter]
    simp [numShared]
  rw [Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_add_distrib, ← Finset.mul_sum, h4, sum_mm] at h1
  omega

/-- **The corollary of 040d**, for every flat system with eleven bases: from the local bounds here and those of 042c. -/
theorem total (H : LocalBounds) (H' : MarkedComparisons.LocalBounds) : Total := by
  intro V _ x S
  have he := edges S
  have h1 := extraPairs H x S
  have h2 := complete x S
  suffices (Fintype.card V = 29 → 31 ≤ numExtra (orthGraph x)) ∧ (Fintype.card V = 30 → 32 ≤ numExtra (orthGraph x)) from
    ⟨fun h => ⟨this.1 h, by have := this.1 h; omega⟩, fun h => ⟨this.2 h, by have := this.2 h; omega⟩⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h1.1 h
    rcases h2.1 h with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ | ⟨s, hs, T⟩
    · by_cases h0 : numWith (orthGraph x) 2 = 1
      · exact a1 b1 h0
      · have := a2 b1 (by omega); omega
    · have := a3 b1 b2; omega
    · have := a4 b1 b2 b3; omega
    · obtain ⟨c0, c1, c2⟩ := (MarkedComparisons.extraPairs H' x s T).1 h
      interval_cases s
      · have := c0 rfl; omega
      · have := c1 rfl; omega
      · have := c2 rfl; omega
  · obtain ⟨a1, a2⟩ := h1.2 h
    rcases h2.2 h with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨s, hs, T⟩
    · exact a1 b1
    · have := a2 b1 b2; omega
    · obtain ⟨c0, c1⟩ := (MarkedComparisons.extraPairs H' x s T).2 h
      interval_cases s
      · have := c0 rfl; omega
      · have := c1 rfl; omega

/-- **The theorem of 040d, from the one part of the table for the private rays that is not proved here.** -/
theorem extraPairs_rest (H : PrivateRest) : ExtraPairs := extraPairs (localBounds' H)

/-- **The corollary of 040d, without hypotheses**: a flat system with eleven bases has at least 64 right angles on 29 rays and
at least 65 on 30 rays. -/
theorem total_unconditional : Total := by
  intro V _ x S
  have he := edges S
  obtain ⟨h1, h2⟩ := extra_plain S
  exact ⟨fun h => ⟨h1 h, by have := h1 h; omega⟩, fun h => ⟨h2 h, by have := h2 h; omega⟩⟩

end ManyMates
