import ThreeForced.Count
import TwoMoreLines.High

/-!
# The graph of the centres: 055d, section 4, end

`sum_zz_sq`: `∑ z (z - 1) ≤ w (w - 1)`: two centres have at most one common centre mate (no ring of four).
`centres_lt`: the sum of the costs of the centres is too small for (4), for three to seven centres.
The text counts the types of the edges of a graph on the bases; here one linear inequality does it for `w ≥ 4`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeForced

open EndPrices ManyMates
open EndpointCaps (Sh mem_Sh)
open TurnsHarmonic (mem_mates_of)

variable {V : Type} [Fintype V] {x : V → E} {N : ℕ}

local notation "𝔾" => orthGraph x

/-- **The table for the private rays** (042c, 040d): proved in `AngleTables`, `ManyMates` and `TwoMoreLines`; no hypothesis. -/
theorem privateTable : ManyMates.PrivateTable := (ManyMates.localBounds' TwoMoreLines.privateRest).priv

/-- The centre mates. -/
noncomputable def cmates (G : SimpleGraph V) (v : V) : Finset V := {u ∈ mates G v | IsShared G u}

theorem card_cmates (G : SimpleGraph V) (v : V) : (cmates G v).card = zz G v := rfl

theorem cmates_adj {G : SimpleGraph V} {v u : V} (h : u ∈ cmates G v) : G.Adj v u ∧ IsShared G u := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
  simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  exact ⟨h1.1, h2⟩

theorem cmates_symm {G : SimpleGraph V} {v u : V} (hv : IsShared G v) (h : u ∈ cmates G v) : v ∈ cmates G u := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
  simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  refine Finset.mem_filter.2 ⟨?_, hv⟩
  simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨h1.1.symm, fun hp => h1.2 (partner_symm hp)⟩

/-- **Two centres have at most one common centre mate.** -/
theorem sum_zz_sq (h : NoSquare 𝔾) : ∑ v ∈ Sh 𝔾, zz 𝔾 v * (zz 𝔾 v - 1) ≤ (Sh 𝔾).card * ((Sh 𝔾).card - 1) := by
  have e : ∀ s : Finset V, s.offDiag.card = s.card * (s.card - 1) := fun s => by
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  rw [← e, Finset.sum_congr rfl fun v _ => (by rw [← card_cmates, ← e] : zz 𝔾 v * (zz 𝔾 v - 1) = (cmates 𝔾 v).offDiag.card),
    ← Finset.card_biUnion]
  · refine Finset.card_le_card fun p hp => ?_
    obtain ⟨v, -, h2⟩ := Finset.mem_biUnion.1 hp
    rw [Finset.mem_offDiag] at h2 ⊢
    exact ⟨mem_Sh.2 (cmates_adj h2.1).2, mem_Sh.2 (cmates_adj h2.2.1).2, h2.2.2⟩
  · intro v _ u _ hvu
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    rw [Finset.mem_offDiag] at hp hp'
    exact h v u p.1 p.2 hvu hp.2.2 (cmates_adj hp.1).1 (cmates_adj hp.2.1).1 (cmates_adj hp'.1).1 (cmates_adj hp'.2.1).1

/-- The cost with the 80000 for a forced one that is a centre. -/
noncomputable def sz (x : V → E) (Z : Set V) (v : V) : ℝ := sv x v + if v ∈ Z then 80000 else 0

variable (S : Bounded x N) {Z : Set V} (hZ : ∀ v ∈ Z, zz (orthGraph x) v = 0)
include S hZ

theorem sz_le {v : V} (hv : IsShared 𝔾 v) : sz x Z v ≤ 265440 + 19180 * ((zz 𝔾 v * (zz 𝔾 v - 1) : ℕ) : ℝ) := by
  have h4 := zz_le S hv
  unfold sz
  by_cases h0 : zz 𝔾 v = 0
  · have := (sv_zero S hv h0).1
    rw [h0]
    split_ifs <;> norm_num <;> linarith
  · rw [ite_eq_right (fun h => h0 (hZ v h))]
    have h : zz 𝔾 v = 1 ∨ zz 𝔾 v = 2 ∨ zz 𝔾 v = 3 ∨ zz 𝔾 v = 4 := by omega
    rcases h with h | h | h | h
    · have := sv_one S hv h; rw [h]; norm_num; linarith
    · have := (sv_two S hv h).1; rw [h]; norm_num; linarith
    · have := sv_three S hv h; rw [h]; norm_num; linarith
    · have := sv_four S hv h; rw [h]; norm_num; linarith

/-- **The centres are too cheap**, for three to seven of them. -/
theorem centres_lt {w : ℕ} (hw : (Sh 𝔾).card = w) (h3 : 3 ≤ w) (h7 : w ≤ 7) :
    ∑ v ∈ Sh 𝔾, sz x Z v < 826690 + 488280 * ((w : ℝ) - 3) := by
  have h1 := Finset.sum_le_sum fun v (hv : v ∈ Sh 𝔾) => sz_le S hZ (mem_Sh.1 hv)
  rw [Finset.sum_add_distrib, Finset.sum_const, hw, nsmul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum] at h1
  have h2 := sum_zz_sq S.sq
  rw [hw] at h2
  have h2' : ((∑ v ∈ Sh 𝔾, zz 𝔾 v * (zz 𝔾 v - 1) : ℕ) : ℝ) ≤ ((w * (w - 1) : ℕ) : ℝ) := by exact_mod_cast h2
  rcases h3.eq_or_lt with h | h
  swap
  · interval_cases w <;> norm_num at h1 h2' ⊢ <;> linarith
  subst h
  -- three centres
  norm_num
  by_cases hp : ∃ v ∈ Sh 𝔾, zz 𝔾 v = 2 ∧ ¬Tri x v
  · obtain ⟨v, hv, hz, ht⟩ := hp
    have hvs := mem_Sh.1 hv
    have hc : (cmates 𝔾 v) = (Sh 𝔾).erase v := by
      refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [Finset.card_erase_of_mem hv, hw, card_cmates, hz])
      obtain ⟨a, b⟩ := cmates_adj hu
      exact Finset.mem_erase.2 ⟨a.ne', mem_Sh.2 b⟩
    have hother : ∀ a ∈ (Sh 𝔾).erase v, sz x Z a ≤ 217560 := by
      intro a ha
      have has := mem_Sh.1 (Finset.mem_erase.1 ha).2
      have hav : a ∈ cmates 𝔾 v := by rw [hc]; exact ha
      have hva := cmates_symm hvs hav
      have hz1 : zz 𝔾 a = 1 := by
        have h1 : 0 < zz 𝔾 a := Finset.card_pos.2 ⟨v, hva⟩
        by_contra hne
        obtain ⟨b, hb, hbv⟩ := Finset.exists_mem_ne (s := cmates 𝔾 a) (by rw [card_cmates]; omega) v
        obtain ⟨b1, b2⟩ := cmates_adj hb
        have hb' : b ∈ cmates 𝔾 v := by rw [hc]; exact Finset.mem_erase.2 ⟨hbv, mem_Sh.2 b2⟩
        refine ht ⟨{v, a, b}, base_of (cmates_adj hav).1 (cmates_adj hb').1 b1, by simp, ?_⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      unfold sz
      rw [ite_eq_right (fun h => by have := hZ a h; omega)]
      have := sv_one S has hz1
      linarith
    have h4 : sz x Z v ≤ 303800 := by
      unfold sz
      rw [ite_eq_right (fun h => by have := hZ v h; omega)]
      have := (sv_two S hvs hz).1
      linarith
    have h5 := Finset.sum_le_sum hother
    rw [Finset.sum_const, Finset.card_erase_of_mem hv, hw] at h5
    norm_num at h5
    rw [← Finset.add_sum_erase _ _ hv]
    linarith
  · push Not at hp
    have h6 : ∀ v ∈ Sh 𝔾, sz x Z v ≤ 265440 := by
      intro v hv
      have hvs := mem_Sh.1 hv
      have hlt : zz 𝔾 v ≤ 2 := by
        have : cmates 𝔾 v ⊆ (Sh 𝔾).erase v := fun u hu => by
          obtain ⟨a, b⟩ := cmates_adj hu
          exact Finset.mem_erase.2 ⟨a.ne', mem_Sh.2 b⟩
        have := Finset.card_le_card this
        rwa [Finset.card_erase_of_mem hv, hw, card_cmates] at this
      by_cases h2 : zz 𝔾 v = 2
      · unfold sz
        rw [ite_eq_right (fun h => by have := hZ v h; omega)]
        have := (sv_two S hvs h2).2 (hp v hv h2)
        linarith
      · have := sz_le S hZ hvs
        have h : zz 𝔾 v = 0 ∨ zz 𝔾 v = 1 := by omega
        rcases h with h | h <;> rw [h] at this <;> norm_num at this <;> linarith
    have h7 := Finset.sum_le_sum h6
    rw [Finset.sum_const, hw] at h7
    norm_num at h7
    linarith

omit S hZ in
/-- **What remains for ten bases**: `10⁷ J` for the three forced ones cannot be at most 540000 plus 80000 for each of them that is a
centre, if there are three to seven centres. -/
theorem ten_impossible (S : Bounded x 10) (hG : ForcedSet 𝔾 (bases 𝔾) Z) (hZ : ∀ v ∈ Z, zz 𝔾 v = 0)
    {w : ℕ} (hw : (Sh 𝔾).card = w) (h3 : 3 ≤ w) (h7 : w ≤ 7)
    (hJ : 10 ^ 7 * PatternRule.dir.real (AllWin (bases 𝔾) x Z) ≤ 540000 + 80000 * ({v ∈ Sh 𝔾 | v ∈ Z}.card : ℝ)) : False := by
  have h1 := centres_lt S hZ hw h3 h7
  have hn := (counts S.flat).2
  rw [S.card] at hn
  have hs : numShared 𝔾 = w := hw
  rw [hs] at hn
  have h2 := count_main S hG privateTable rfl hw h7
  have e : (numPrivate 𝔾 : ℝ) = 30 - 2 * w := by
    have : ((numPrivate 𝔾 + 2 * w : ℕ) : ℝ) = ((3 * 10 : ℕ) : ℝ) := by rw [hn]
    push_cast at this; linarith
  have e2 : ∑ v ∈ Sh 𝔾, sz x Z v = ∑ v ∈ Sh 𝔾, sv x v + 80000 * ({v ∈ Sh 𝔾 | v ∈ Z}.card : ℝ) := by
    unfold sz
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm (80000 : ℝ)]
  have h0 : (0 : ℝ) ≤ (Turns.untouched x (bases 𝔾) : ℝ) := Nat.cast_nonneg _
  rw [e, show ((10 : ℕ).choose 2 : ℝ) = 45 by norm_num [Nat.choose]] at h2
  rw [e2] at h1
  push_cast at h2
  nlinarith

end ThreeForced
