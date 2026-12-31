import HigherCounts.Averaging

/-!
# Counting: the pairs of bases without a contact, and the right angles
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace HigherCounts

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq capP_le total_count gain gainN gainN_le
open MarkedComparisons hiding cost_private cost_centre CentreBound PrivateBound capC CentreTable PrivateTable LocalBounds
  ExtraPairs total_raw exists_marks kd kd_priv kd_ne kd_eq_priv
open ManyMates hiding dv dv_mixed dv_pair sum_dv_le contacts_at untouched_eq Flat11 costS cost_private cost_centre rat
open Turns hiding mates
open SharedWinner (basesAt Shared)
open WeightedWinners EndPrices
open EndpointCaps (numWith Sh mem_Sh)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- The sum of the degrees `m`, and that of the `q` over the private rays. -/
theorem sums (S : Flat12 x) :
    ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) + ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) = 2 * numExtra 𝔾 ∧
    ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) + ∑ v with ¬IsShared 𝔾 v, (qq 𝔾 v : ℝ) = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) := by
  have hE : ∑ v, (mm 𝔾 v : ℝ) = 2 * (numExtra 𝔾 : ℝ) := by exact_mod_cast sum_mm (G := 𝔾)
  have hQ : ∑ v, (qq 𝔾 v : ℝ) = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) := by
    have e1 : ∀ v, (qq 𝔾 v : ℝ) = ∑ u ∈ Sh 𝔾, if Partner 𝔾 v u then 1 else 0 := by
      intro v
      rw [Finset.sum_boole]
      congr 1; unfold qq; congr 1; ext u; simp only [Finset.mem_filter, mem_par, mem_Sh]; tauto
    have e2 : ∀ u, (mm 𝔾 u : ℝ) = ∑ v, if Partner 𝔾 v u then 1 else 0 := by
      intro u
      rw [Finset.sum_boole]
      congr 1; unfold mm; congr 1; ext v
      simp only [Finset.mem_filter, mem_par, Finset.mem_univ, true_and]
      exact ⟨partner_symm, partner_symm⟩
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => (e2 u).symm
  rw [split_sh (x := x)] at hE hQ
  exact ⟨by linarith, hQ⟩

/-- **`U`** of 066h, section 4: `66 - w - s - E - M - ∑ q / 2`, `s = ∑ z / 2`. -/
theorem U_eq (S : Flat12 x) : (untouched x (bases 𝔾) : ℝ) = 66 - (Sh 𝔾).card - numExtra 𝔾 - ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ)
    - (∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ)) / 2 - (∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ)) / 2 := by
  have hU := untouched_eq S
  obtain ⟨hE, hQ⟩ := sums S
  have hcon : ∑ v, conG x (bases 𝔾) (fun _ _ _ => 1) v =
      2 * ∑ v ∈ Sh 𝔾, mq x v + ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) + ∑ v with ¬IsShared 𝔾 v, mq x v := by
    rw [split_sh (x := x), Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun v hv => by rw [contacts_at S, ite_eq_left (mem_Sh.1 hv)]
    · exact Finset.sum_congr rfl fun v hv => by rw [contacts_at S, ite_eq_right (Finset.mem_filter.1 hv).2]
  have m1 : ∑ v ∈ Sh 𝔾, mq x v = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) + ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => mq_eq S.flat v
  have m2 : ∑ v with ¬IsShared 𝔾 v, mq x v =
      ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) + ∑ v with ¬IsShared 𝔾 v, (qq 𝔾 v : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => mq_eq S.flat v
  rw [hcon, m1, m2] at hU
  linarith

/-- The right angles are those of the bases, three each, and the extra ones. -/
theorem edges (S : Flat12 x) : (𝔾).edgeFinset.card = 36 + numExtra 𝔾 := by
  have h1 := (𝔾).sum_degrees_eq_twice_card_edges
  have h2 : ∀ v, (𝔾).degree v = 2 * numBases 𝔾 v + mm 𝔾 v := by
    intro v
    rw [← card_mates S.sq, ← SimpleGraph.card_neighborFinset_eq_degree, mates, mm, partners]
    have := Finset.card_filter_add_card_filter_not (s := (𝔾).neighborFinset v) (fun u => Partner 𝔾 v u)
    rw [← this, add_comm]
    congr 1 <;> congr 1 <;> ext u <;> simp
    exact fun h => h.1
  obtain ⟨n1, n2⟩ := counts S.flat
  rw [S.twelve] at n2
  have h4 : ∑ u, numBases 𝔾 u = Fintype.card V + numShared 𝔾 := by
    have : ∀ u ∈ (Finset.univ : Finset V), numBases 𝔾 u = 1 + if IsShared 𝔾 u then 1 else 0 :=
      fun u _ => by rw [numBases_eq S.flat]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.card_filter]
    simp [numShared]
  rw [Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_add_distrib, ← Finset.mul_sum, h4, sum_mm] at h1
  omega

end HigherCounts
