import BlockedCandidates.Full
import BlockedCandidates.Second

/-!
# The ring of six bases at 30 rays (section 5)

`rows`: the check leaves two pairs `M`, `H`.  `six_ring`: the bound `0.92` for the sum of the six turns excludes them.
-/

open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget
open ReflectedRepairs (ex cm priv OfType cen pOne surplus RayCritical mem_priv uu)
open ElevenThrough28 (deg dec gr lv6 lv7 AdjL)
open SixCycles (turn Ring6)

/-- The ring. -/
def e6 : List ℕ := dec 6 (gr lv6 16)

theorem e6_eq : e6 = [61, 62, 74, 86, 98, 109] := by decide +kernel

theorem six_index : ∀ i < 27, codesOf (dec 6 (gr lv6 i)) = [0, 0, 6, 0, 0, 0] → i = 16 := by
  have h : ((List.range 27).all fun i => !(codesOf (dec 6 (gr lv6 i)) == [0, 0, 6, 0, 0, 0]) || i == 16) = true := by decide +kernel
  intro i hi g
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [g] at this; simpa using this

/-- **The rows** `M = 6`, `H = 0, 1`. -/
theorem rows : chkS skip6 full 30 26 e6 = true := by decide +kernel

/-- The savings of the bases: one private ray with `m = 1` saves at least `120221`, in the ring `156031`. -/
theorem sv6 : ((List.range 12).all fun i => (List.range 4).all fun k => Nat.beq k 0 || Nat.blt (3 - deg e6 i) k ||
    (Nat.ble 120221 (sve full e6 true i k) && (Nat.beq (deg e6 i) 0 || Nat.ble 156031 (sve full e6 true i k)))) = true := by decide +kernel

/-- The least savings for two and for three of these rays. -/
theorem mn6 : (minT 24 ((List.range 12).map (sl full e6 true 3))).getD 2 0 = 216050 ∧ (minT 24 ((List.range 12).map (sl full e6 true 3))).getD 3 0 = 234809 := by decide +kernel

theorem ev6 : evens e6 = 0 := by decide +kernel
theorem ab6 : ∀ c ∈ e6, ca e6 c = 1 ∧ cb e6 c = 1 := by rw [e6_eq]; decide

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {B : ℕ → Finset V} {ct : ℕ → V}

/-- The bases in the order of the ring, and the rays between them. -/
lemma ring6 (L : Lab T e6 B ct) : Ring6 T (fun i : Fin 6 => B (![5, 6, 8, 10, 9, 7] i)) (fun i : Fin 6 => ct (![61, 74, 98, 109, 86, 62] i)) := by
  have m := fun c hc => L.ct_mem c (show c ∈ e6 by rw [e6_eq]; exact hc)
  have inj : Function.Injective (![5, 6, 8, 10, 9, 7] : Fin 6 → ℕ) := by decide
  have lt : ∀ i, (![5, 6, 8, 10, 9, 7] : Fin 6 → ℕ) i < 12 := by decide
  refine ⟨fun i => L.mem _ (lt i), fun i j h => inj (L.inj _ (lt i) _ (lt j) h), fun i => ?_, fun i => ?_⟩
  · fin_cases i
    exacts [(m 61 (by simp)).1, (m 74 (by simp)).1, (m 98 (by simp)).1, (m 109 (by simp)).2, (m 86 (by simp)).2, (m 62 (by simp)).2]
  · fin_cases i
    exacts [(m 61 (by simp)).2, (m 74 (by simp)).2, (m 98 (by simp)).2, (m 109 (by simp)).1, (m 86 (by simp)).1, (m 62 (by simp)).1]

lemma g_sum {f : Fin 6 → ℝ} (h : 0.92 ≤ ∑ i, f i) : 0.967 ≤ ∑ i, gF (f i) := by
  unfold gF
  rw [Fin.sum_univ_six] at h ⊢
  nlinarith [sq_nonneg (f 0 - 0.1533), sq_nonneg (f 1 - 0.1533), sq_nonneg (f 2 - 0.1533), sq_nonneg (f 3 - 0.1533), sq_nonneg (f 4 - 0.1533), sq_nonneg (f 5 - 0.1533)]

lemma uu_line (m : ℕ) : uu 1 1 m + (if m = 1 then 0 else 68428) ≤ 379476 + 155524 * m := by
  rcases m with _ | _ | m
  · decide
  · decide
  · have : uu 1 1 (m + 2) = (m + 2 + 1 + 1) * 155524 := rfl
    rw [this, if_neg (by omega)]; omega

/-- **The ring of six bases does not occur with 26 extra pairs.** -/
theorem six_ring (hS : SavingsTable) (hB : PairedMarks 131713) (hM : MarkTurn) {J : ℕ → ℝ} (hJ : ThreeWinners J) (hj : ∀ k ≤ 3, J k ≤ 490000 + 60000 * k)
    (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (unc : GraphUncolourable G T) (hcr : RayCritical G T)
    (L : Lab T e6 B ct) (hn : (T.biUnion id).card = 30) (hE : numExtra G T = 26) : False := by
  have r := L.excluded_fullS hS hB hJ hj hx hT hF unc hcr rows hn hE
  obtain ⟨a, b, hab⟩ := types hF
  have hL := linear_of_embedding hx hT
  have hpos : ∀ v ∈ priv T, 1 ≤ ex G T v := fun v hv => ReflectedRepairs.private_pos unc hcr (mem_priv.1 hv)
  have hc : ∀ v, Shared T v → a v + b v ≤ 1 → 1 ≤ ex G T v := fun v hv h1 => active_le hT unc hcr (hab v hv).1 (hab v hv).2 h1
  have ab : ∀ v, Shared T v → a v = 1 ∧ b v = 1 := fun v hv => by
    obtain ⟨c, hc, rfl⟩ := L.exists_code hL hv
    obtain ⟨h1, h2⟩ := L.type_eq hL hF hab hc
    rw [h1, h2]; exact ab6 c hc
  have sumS : ∀ f : V → ℝ, ∑ v with Shared T v, f v = ∑ i : Fin 6, f (ct (![61, 74, 98, 109, 86, 62] i)) := fun f => by
    rw [L.sum_shared hL hF, e6_eq, Fin.sum_univ_six]
    simp [List.sum_cons]; ring
  have card6 : ∑ v with Shared T v, (1:ℝ) = 6 := by rw [sumS]; norm_num
  -- the turns
  have tu : 0.967 ≤ ∑ v with Shared T v, gF (turn T x v) := by
    rw [sumS]; exact g_sum ((ring6 L).turns hx hT hF)
  -- the numbers
  obtain ⟨n1, n2⟩ := cover_count hT hF
  have hw : numShared T = 6 := by
    have : (numShared T : ℝ) = 6 := by rw [← card6]; unfold numShared; simp
    exact_mod_cast this
  have sE : ∑ v ∈ priv T, ex G T v + ∑ v with Shared T v, ex G T v = 52 := by
    have := ReflectedRepairs.sum_ex (G := G) (T := T); rw [hE] at this; exact_mod_cast this
  have sP : pOne G T + ∑ v ∈ priv T, ex G T v = 48 + surplus G T := by
    have : pOne G T + ∑ v ∈ priv T, ex G T v = 2 * (priv T).card + surplus G T := by
      unfold pOne surplus
      rw [Finset.card_filter, Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have := hpos v hv
      split_ifs <;> omega
    omega
  simp only [skip6, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at r
  obtain ⟨rM, rH⟩ := r
  have rd : ∑ v ∈ priv T, ex G T v = 46 := by omega
  have ro : (OddCycles.oddRings T).card = 0 := by have := L.rings_le hx hT hF; rw [ev6] at this; omega
  have rM' : ∑ v with Shared T v, (ex G T v : ℝ) = 6 := by exact_mod_cast rM
  have rd' : ∑ v ∈ priv T, (ex G T v : ℝ) = 46 := by exact_mod_cast rd
  -- the savings
  have sv : ∀ c, ∑ t ∈ T, saving c G T t = ((List.range 12).map fun i => sve full e6 c i (ones G T (B i))).sum := fun c => by
    rw [L.sum_bases]
    exact congrArg _ (List.map_congr_left fun i hi => L.saving_eq hT hL hF c (List.mem_range.1 hi))
  have on : ((List.range 12).map fun i => ones G T (B i)).sum = pOne G T := by rw [← sum_ones, L.sum_bases]
  have ol := fun i (hi : i ∈ List.range 12) => L.ones_le hT hL hF (List.mem_range.1 hi)
  have least : (minT 24 ((List.range 12).map (sl full e6 true 3))).getD (pOne G T) 0 ≤ ∑ t ∈ T, saving true G T t := by
    have := minT_sound 24 (sl full e6 true 3) (fun i => ones G T (B i)) (List.range 12) (fun i hi => by simp [sl]; have := ol i hi; omega) (by rw [on]; omega)
    rw [on] at this
    refine this.trans (le_of_eq ?_)
    rw [sv]
    exact congrArg _ (List.map_congr_left fun i hi => by unfold sl; rw [range_get _ _ (by have := ol i hi; omega)]; rfl)
  have cd : ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * ((a v : ℝ) + b v)) = 446582 * 6 + 122963 * 12 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, rM', ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_congr rfl fun v hv => show ((a v : ℝ) + b v) = 2 * 1 by obtain ⟨h1, h2⟩ := ab v (Finset.mem_filter.1 hv).2; rw [h1, h2]; norm_num, ← Finset.mul_sum, card6]; norm_num
  have tg : ∑ v with Shared T v, ((a v : ℝ) + b v) * gF (turn T x v) = 2 * ∑ v with Shared T v, gF (turn T x v) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv => by obtain ⟨h1, h2⟩ := ab v (Finset.mem_filter.1 hv).2; rw [h1, h2]; norm_num
  have h0 : (0:ℝ) ≤ surplus G T := Nat.cast_nonneg _
  have pr11 : ∀ v, Shared T v → price (a v) (b v) (ex G T v) = uu 1 1 (ex G T v) := fun v hv => by
    obtain ⟨h1, h2⟩ := ab v hv; rw [h1, h2]; rfl
  -- a ring base with a private ray with `m = 1`, or a centre with `m ≠ 1`: the prices
  have cost1 := second_turn hS hx hT hF hab hpos hc (U := fun v => price (a v) (b v) (ex G T v)) (fun v _ => Or.inl rfl) hM unc
  rw [rd', cd, tg, ro] at cost1
  have line : ∑ v with Shared T v, (price (a v) (b v) (ex G T v) : ℝ) + ∑ v with Shared T v, (if ex G T v = 1 then (0:ℝ) else 68428) ≤ 6 * 535000 := by
    have : ∑ v with Shared T v, ((379476:ℝ) * 1 + 155524 * ex G T v) = 6 * 535000 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, card6, rM']; norm_num
    rw [← this, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [pr11 v (Finset.mem_filter.1 hv).2]
    have := uu_line (ex G T v)
    have : ((uu 1 1 (ex G T v) + (if ex G T v = 1 then 0 else 68428) : ℕ) : ℝ) ≤ ((379476 + 155524 * ex G T v : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢; linarith
  have lowS : (216050:ℝ) ≤ ∑ t ∈ T, (saving true G T t : ℝ) ∧ (surplus G T = 1 → (234809:ℝ) ≤ ∑ t ∈ T, (saving true G T t : ℝ)) := by
    obtain ⟨m2, m3⟩ := mn6
    rcases rH with h | h
    · have : pOne G T = 2 := by omega
      rw [this, m2] at least
      exact ⟨by exact_mod_cast least, fun h' => by omega⟩
    · have : pOne G T = 3 := by omega
      rw [this, m3] at least
      have : (234809:ℝ) ≤ ∑ t ∈ T, (saving true G T t : ℝ) := by exact_mod_cast least
      exact ⟨by linarith, fun _ => this⟩
  -- all centres have `m = 1`
  have all1 : ∀ v, Shared T v → ex G T v = 1 := by
    by_contra hno
    push Not at hno
    obtain ⟨v, sv, v1⟩ := hno
    have two : ∃ w, Shared T w ∧ w ≠ v ∧ ex G T w ≠ 1 := by
      by_contra h
      push Not at h
      have mv : v ∈ Finset.univ.filter (Shared T) := by simpa using sv
      have : ∑ w ∈ (Finset.univ.filter (Shared T)).erase v, ex G T w = 5 := by
        rw [Finset.sum_congr rfl fun w hw => h w (Finset.mem_filter.1 (Finset.mem_of_mem_erase hw)).2 (Finset.ne_of_mem_erase hw), Finset.sum_const, Finset.card_erase_of_mem mv]
        have : (Finset.univ.filter (Shared T)).card = 6 := hw
        rw [this]; rfl
      rw [← Finset.add_sum_erase _ _ mv] at rM
      omega
    obtain ⟨w, sw, wv, w1⟩ := two
    have : (136856:ℝ) ≤ ∑ v with Shared T v, (if ex G T v = 1 then (0:ℝ) else 68428) := by
      have sub : ({v, w} : Finset V) ⊆ Finset.univ.filter (Shared T) := fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> simpa
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub fun u _ _ => by split_ifs <;> norm_num)
      rw [Finset.sum_pair wv.symm, if_neg v1, if_neg w1]; norm_num
    norm_num at cost1
    linarith [lowS.1]
  have z0 : (0:ℝ) ≤ ∑ v with Shared T v, (if ex G T v = 1 then (0:ℝ) else 68428) := Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num
  by_cases ring : ∃ i ∈ List.range 12, deg e6 i ≠ 0 ∧ ones G T (B i) ≠ 0
  · -- its saving and that of a second ray
    obtain ⟨i, hi, di, oi⟩ := ring
    have each : ∀ k ∈ List.range 12, ones G T (B k) ≠ 0 → 120221 ≤ sve full e6 true k (ones G T (B k)) ∧ (deg e6 k ≠ 0 → 156031 ≤ sve full e6 true k (ones G T (B k))) := fun k hk ok => by
      have h := List.all_eq_true.1 (List.all_eq_true.1 sv6 k hk) (ones G T (B k)) (List.mem_range.2 (by have := ol k hk; omega))
      have := ol k hk
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
      omega
    have d1 : ones G T (B i) ≤ 1 := by
      have := ol i hi
      have : ∀ i ∈ List.range 12, deg e6 i = 0 ∨ deg e6 i = 2 := by rw [e6_eq]; decide
      have := this i hi; omega
    have other : ∃ k ∈ List.range 12, k ≠ i ∧ ones G T (B k) ≠ 0 := by
      by_contra h
      push Not at h
      have : ((List.range 12).map fun i => ones G T (B i)).sum = ∑ k ∈ Finset.range 12, ones G T (B k) := rfl
      rw [this, Finset.sum_eq_single_of_mem i (by simpa using hi) fun k hk ki => h k (by simpa using hk) ki] at on
      omega
    obtain ⟨k, hk, ki, ok⟩ := other
    have : 276252 ≤ ∑ t ∈ T, saving true G T t := by
      rw [sv]
      have e : ((List.range 12).map fun i => sve full e6 true i (ones G T (B i))).sum = ∑ k ∈ Finset.range 12, sve full e6 true k (ones G T (B k)) := rfl
      have sub : ({i, k} : Finset ℕ) ⊆ Finset.range 12 := fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        exacts [by simpa using hi, by simpa using hk]
      have := Finset.sum_le_sum_of_subset (f := fun k => sve full e6 true k (ones G T (B k))) sub
      rw [Finset.sum_pair ki.symm] at this
      have := (each i hi oi).2 di
      have := (each k hk ok).1
      rw [e]; omega
    have : (276252:ℝ) ≤ ∑ t ∈ T, (saving true G T t : ℝ) := by exact_mod_cast this
    norm_num at cost1
    linarith
  · -- the raw costs of the centres
    push Not at ring
    have cost2 := second_turn hS hx hT hF hab hpos hc (U := fun v => 234938 + 2 * (155524 - 60000 * gF (turn T x v))) (fun v hv => Or.inr
      ⟨(ab v hv).1, (ab v hv).2, all1 v hv, fun t ht => ?_, rfl⟩) hM unc
    · rw [rd', cd, tg, ro] at cost2
      have e : ∑ v with Shared T v, ((234938:ℝ) + 2 * (155524 - 60000 * gF (turn T x v))) = 545986 * 6 - 120000 * ∑ v with Shared T v, gF (turn T x v) := by
        rw [← card6, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [e] at cost2
      norm_num at cost2
      rcases rH with h | h
      · rw [h] at cost2; norm_num at cost2; linarith [lowS.1]
      · rw [h] at cost2; norm_num at cost2; linarith [lowS.2 h]
    · obtain ⟨tT, vt⟩ := mem_through.1 ht
      obtain ⟨i, hi, rfl⟩ := L.surj t tT
      refine ring i (List.mem_range.2 hi) ?_
      rw [← L.card_shared hL hF hi]
      exact (Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨vt, hv⟩⟩).ne'

/-- **The theorem, 30 rays, as in the text.** -/
theorem thirty_of (hS : SavingsTable) (hB : PairedMarks 131713) (hM : MarkTurn) {J : ℕ → ℝ} (hJ : ThreeWinners J) (hj : ∀ k ≤ 3, J k ≤ 490000 + 60000 * k) : Thirty := by
  intro V _ x G T hx hT hF unc hcr h12 h30
  obtain ⟨n1, n2⟩ := cover_count hT hF
  have hL := linear_of_embedding hx hT
  have := (the_table_critical x G T hx hT hF unc hcr).2.2.2.1 h30 h12
  by_cases e : numExtra G T = 26
  · refine Or.inr ⟨e, ?_⟩
    obtain ⟨B0, h0, hl⟩ := no_loose hx hT hF unc hcr h12 (Or.inr ⟨h30, e⟩)
    obtain ⟨i, hi, B, ct, L⟩ := exists_lab hx hT hF h12 h0 hl ElevenThrough28.comp6 ElevenThrough28.codes6 (by omega)
    rcases mem_of_or (ok30_all i hi) with h | h
    · exact (L.excluded_full hS hB hJ hj hx hT hF unc hcr h h30 e).elim
    · rcases List.mem_cons.1 h with h | h
      · obtain rfl := six_index i hi h
        exact (six_ring hS hB hM hJ hj hx hT hF unc hcr L h30 e).elim
      · rw [L.codes_eq hL hF]; simpa [ex30] using h
  · left; omega

theorem thirty (hS : SavingsTable) (hB : PairedMarks 131713) (hM : MarkTurn) (hJ : ThreeWinners jText) : Thirty := thirty_of hS hB hM hJ j_text

end BlockedCandidates
