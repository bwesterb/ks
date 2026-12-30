import OverlapIslands.Cert10
import OverlapIslands.Cert11
import OverlapIslands.Cert12
import OverlapIslands.Cert13
import OverlapIslands.Sectors

/-!
# Eleven bases on at most 30 rays: at least 34 islands in at least 28 sectors (math-model 039)

All definitions and statements are in `Statement.lean`.
-/

open Set
open Classical TriangleRules OneMistake Islands

namespace OverlapIslands

open StarBases (sh)
open Independent (atn atn_le)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- `F(1)` to eight digits. -/
lemma F_one_lt' : F 1 < 0.02052948 := by
  have hπ := Real.pi_pos
  have r0 : 0 < √2 := by positivity
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have c1 : (0.7071067811:ℝ) < 1 / √2 := by
    rw [lt_div_iff₀ r0, ← lt_div_iff₀' (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  have b : (0.3398369094:ℝ) ≤ Real.arcsin (1 / 3) := by
    rw [arcsin_eq (m := 2 / 3) (by norm_num) (by norm_num)]
    refine le_trans ?_ (Real.arctan_mono (show (0.35355339055:ℝ) ≤ _ by linarith))
    exact le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 12) (by decide) (by norm_num))
  have p2 := Real.pi_lt_d20
  rw [F_one, show 3 * Real.arcsin (1 / 3) / (Real.pi * √2) = 3 * (1 / √2) * Real.arcsin (1 / 3) / Real.pi by field_simp]
  have : 0.22947052 < 3 * (1 / √2) * Real.arcsin (1 / 3) / Real.pi := by
    rw [lt_div_iff₀ hπ]
    have := mul_le_mul (show (3 * 0.7071067811 : ℝ) ≤ 3 * (1 / √2) by linarith) b (by norm_num) (by positivity)
    linarith
  linarith

/-- **Area, eleven bases** (math-model 039, first table, rows 11). -/
theorem areaEleven : AreaEleven := fun _ _ hU hT => ⟨area11_29 hU hT, area11_30 hU hT⟩

/-- **Islands, eleven bases.** -/
theorem islandsEleven : IslandsEleven := by
  intro V x T hU hT hn
  have a := area11_30 hU hT hn
  obtain ⟨h1, h2⟩ := island_charge hU
  refine ⟨?_, fun h => ?_⟩
  · by_contra hN
    have : ((islands x T).ncard : ℝ) ≤ 33 := by exact_mod_cast (show (islands x T).ncard ≤ 33 by omega)
    have := mul_le_mul this F_one_lt.le (F_nonneg 1) (by norm_num)
    linarith
  · have : AllApart x T := by
      by_contra hA
      obtain ⟨-, h3⟩ := h2 hA
      rw [h] at h3; push_cast at h3
      linarith [F_one_lt, F_two_lt]
    exact ⟨this, by rw [apart_count hU this, h]⟩

/-- **Occupied sectors, eleven bases.** -/
theorem sectorsEleven : SectorsEleven := by
  intro V x T hU hd hT
  have h := occupied_charge hU hd cost10 hT.le (by norm_num)
  have hD := same_ge hU
  rw [hT] at h hD; push_cast at h hD
  constructor
  · intro hn
    have a := area11_30 hU hT hn
    have hn' : ((T.biUnion id).card : ℝ) ≤ 30 := by exact_mod_cast hn
    by_contra hL
    have : ((occupied x T).ncard : ℝ) ≤ 27 := by exact_mod_cast (show (occupied x T).ncard ≤ 27 by omega)
    linarith
  · intro hn
    have a := area11_29 hU hT hn
    have hn' : ((T.biUnion id).card : ℝ) ≤ 29 := by exact_mod_cast hn
    by_contra hL
    have : ((occupied x T).ncard : ℝ) ≤ 28 := by exact_mod_cast (show (occupied x T).ncard ≤ 28 by omega)
    linarith

/-- **A Kochen-Specker system with eleven bases.** -/
theorem elevenKS : ElevenKS := by
  intro V _ x h hT hn
  have hU := uncolourable_of_ks h
  have hd : Distinct x (bases x) := fun _ _ _ _ v _ w _ hvw r => h.not_parallel v w hvw r
  have c : ∀ n, Fintype.card V ≤ n → (rays (bases x)).card ≤ n := fun n k => (Finset.card_le_univ _).trans k
  refine ⟨(areaEleven x _ hU hT).2 (c _ hn), (islandsEleven x _ hU hT (c _ hn)).1, (sectorsEleven x _ hU hd hT).1 (c _ hn),
    fun k => ((islandsEleven x _ hU hT (c _ hn)).2 k).1, fun h29 => ⟨(areaEleven x _ hU hT).1 (c _ h29),
      (sectorsEleven x _ hU hd hT).2 (c _ h29)⟩⟩

/-- **Exactly 34 islands on at most 29 rays.** -/
theorem tight : Tight := by
  intro V x T hU hT hn hN
  have a := area11_29 hU hT hn
  have fin := finite_islands hU
  have cI : fin.toFinset.card = 34 := by rw [← ncard_eq_toFinset_card _ fin]; exact hN
  have cov : single x T ⊆ ⋃ P ∈ fin.toFinset, P := fun p hp =>
    mem_iUnion₂.2 ⟨island x T p, fin.mem_toFinset.2 ⟨p, hp, rfl⟩, mem_island hp⟩
  have s := (StarBases.sh_mono cov).trans (StarBases.sh_biUnion_le _ _)
  constructor
  · intro P hP
    have hP' := fin.mem_toFinset.2 hP
    rw [← Finset.add_sum_erase _ _ hP'] at s
    have := Finset.sum_le_sum fun Q (hQ : Q ∈ fin.toFinset.erase P) =>
      oneIsland x T hU Q (fin.mem_toFinset.1 (Finset.mem_of_mem_erase hQ))
    rw [Finset.sum_const, Finset.card_erase_of_mem hP', cI, nsmul_eq_mul] at this
    norm_num at this
    linarith [F_one_lt']
  · by_contra hn
    push Not at hn
    have := Finset.sum_le_sum fun Q (hQ : Q ∈ fin.toFinset) => hn Q (fin.mem_toFinset.1 hQ)
    rw [Finset.sum_const, cI, nsmul_eq_mul] at this
    norm_num at this
    linarith

/-- `F(2)` a little better than in `Islands`. -/
lemma F_two_le : F 2 ≤ 0.0256708 := by
  have := (third_lines 2).2
  unfold F; push_cast at this; linarith

/-- The three steps from the area to the counts, for `N` islands and `L` sectors less than claimed. -/
lemma counts (hU : Uncolourable x T) {P : ℝ} {N : ℕ} (a : P < sh (single x T)) (h1 : N * 0.02052948 ≤ P) :
    N + 1 ≤ (islands x T).ncard ∧ ((N - 1) * 0.02052948 + 0.0256708 ≤ P → (islands x T).ncard = N + 1 → AllApart x T) := by
  obtain ⟨k1, k2⟩ := island_charge hU
  constructor
  · by_contra hN
    have : ((islands x T).ncard : ℝ) ≤ N := by exact_mod_cast (show (islands x T).ncard ≤ N by omega)
    have := mul_le_mul this F_one_lt'.le (F_nonneg 1) (by positivity)
    linarith
  · intro h2 h
    by_contra hA
    obtain ⟨k3, k4⟩ := k2 hA
    rw [h] at k4 k3; push_cast at k4
    have : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have := mul_le_mul_of_nonneg_left F_one_lt'.le (sub_nonneg.2 this)
    linarith [F_two_le]

/-- **The other rows** of the first table (math-model 039). -/
theorem otherRows : OtherRows := by
  intro V x T hU
  have hD := same_ge hU
  have occ : ∀ {n : ℕ}, (rays T).card ≤ n → ((T.biUnion id).card : ℝ) ≤ n := fun h => by exact_mod_cast h
  refine ⟨fun hT => ?_, fun hT => ?_, fun hT => ?_⟩
  · have sec : ∀ {P : ℝ}, P < sh (single x T) → 0.8009 ≤ P → (rays T).card ≤ 30 → Distinct x T → 35 ≤ (occupied x T).ncard := by
      intro P a hP hn hd
      have h := occupied_charge hU hd cost9 hT.le (by norm_num)
      rw [hT] at h hD; push_cast at h hD
      have := occ hn; push_cast at this
      by_contra hL
      have : ((occupied x T).ncard : ℝ) ≤ 34 := by exact_mod_cast (show (occupied x T).ncard ≤ 34 by omega)
      linarith
    refine ⟨fun hn => ?_, fun hn => area10_29 hU hT hn⟩
    have a := area10_30 hU hT hn
    have c := counts hU (N := 39) a (by norm_num)
    exact ⟨a, c.1, c.2 (by norm_num), sec a (by norm_num) hn⟩
  · refine ⟨fun hn => ?_, fun hn => ⟨area12_29 hU hT hn, fun hd => ?_⟩⟩
    · have a := area12_30 hU hT hn
      refine ⟨a, (counts hU (N := 28) a (by norm_num)).1, fun hd => ?_⟩
      have h := occupied_charge hU hd cost11 hT.le (by norm_num)
      rw [hT] at h hD; push_cast at h hD
      have := occ hn; push_cast at this
      by_contra hL
      have : ((occupied x T).ncard : ℝ) ≤ 21 := by exact_mod_cast (show (occupied x T).ncard ≤ 21 by omega)
      linarith
    · have a := area12_29 hU hT hn
      have h := occupied_charge hU hd cost11 hT.le (by norm_num)
      rw [hT] at h hD; push_cast at h hD
      have := occ hn; push_cast at this
      by_contra hL
      have : ((occupied x T).ncard : ℝ) ≤ 22 := by exact_mod_cast (show (occupied x T).ncard ≤ 22 by omega)
      linarith
  · refine ⟨fun hn => ?_, fun hn => area13_29 hU hT hn⟩
    have a := area13_30 hU hT hn
    have c := counts hU (N := 22) a (by norm_num)
    refine ⟨a, c.1, c.2 (by norm_num), fun hd => ?_⟩
    have h := occupied_charge hU hd cost12 hT.le (by norm_num)
    rw [hT] at h hD; push_cast at h hD
    have := occ hn; push_cast at this
    by_contra hL
    have : ((occupied x T).ncard : ℝ) ≤ 16 := by exact_mod_cast (show (occupied x T).ncard ≤ 16 by omega)
    linarith

end OverlapIslands
