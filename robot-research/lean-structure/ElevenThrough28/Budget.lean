import ElevenThrough28.Costs
import TwoMoreLines.High

/-!
# The budget (2), for any number of centres

The proofs of `ManyMates` (040d) with one change: a centre may have four centre mates (`capW`: 614000, `two_two`).  Nothing in them uses the number
of rays or of centres: only `Flat11` (eleven bases, every ray in one or two).  The three theorems `cost_centre`, `total_raw_of`, `total_count` are the
texts of `ManyMates/Costs.lean`, `Total.lean` and `Count.lean` without the hypothesis `z ≤ 3`.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ElevenThrough28

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq capP_le total_count gain gainN gainN_le
open MarkedComparisons hiding cost_private cost_centre CentreBound PrivateBound capC CentreTable PrivateTable LocalBounds
  ExtraPairs total_raw exists_marks total_count mid_le
open Turns hiding mates
open TakeOver (share Position)
open SharedWinner (basesAt Shared Wins)
open WeightedWinners EndPrices Polygon Mates
open EndpointCaps (Sh mem_Sh)
open ThreeLoose (numExtra)
open ManyMates hiding cost_centre total_raw_of total_raw total_count

variable {V : Type} [Fintype V] {x : V → E}

section
variable (hx : BowTies.IsRays x) (hf : Flat (orthGraph x))
include hx hf

/-- **A centre**, with any number of centre mates (`ManyMates.cost_centre` without its bound on `z`): `a` of them in the first base, `b` in the second. -/
theorem cost_centre {v : V} (hv : IsShared (orthGraph x) v) {m : ℕ}
    (g : Fin m ≃ {u // u ∈ partners (orthGraph x) v}) :
    ∃ a b : ℕ, b ≤ a ∧ a ≤ 2 ∧ a + b = zz (orthGraph x) v ∧ (a = 2 ↔ Tri x v) ∧
      ∀ {ρ cap : ℝ}, CentreBound a b (fun i => decide (IsShared (orthGraph x) (g i).1)) ρ cap →
      ∀ {ω r : V → V → ℝ}, (∀ a b, 0 < ω a b) →
        (∀ u, ω u v / ω v u = if IsShared (orthGraph x) u then 1 else 1 / ρ) → (∀ u, r v u = 0) →
        ∃ M, GoodM x v M ∧ costS x ω r v M ≤ cap := by
  have h0 := hx.ne_zero
  -- the two bases, the one with more centre mates first
  obtain ⟨t, t', a, b, e, f, ht, ht', hvt, hvt', htt, hba, ha2, e0t, e1t, e0v, e1v, e01, eall, esh, f0t, f1t, f0v, f1v,
      f01, fall, fsh⟩ : ∃ (t t' : Finset V) (a b : ℕ) (e f : ℕ → V), t ∈ bases (orthGraph x) ∧ t' ∈ bases (orthGraph x) ∧
      v ∈ t ∧ v ∈ t' ∧ t ≠ t' ∧ b ≤ a ∧ a ≤ 2 ∧
      e 0 ∈ t ∧ e 1 ∈ t ∧ e 0 ≠ v ∧ e 1 ≠ v ∧ e 0 ≠ e 1 ∧ (∀ u ∈ t, u ≠ v → u = e 0 ∨ u = e 1) ∧
      (∀ i < 2, IsShared (orthGraph x) (e i) ↔ i < a) ∧
      f 0 ∈ t' ∧ f 1 ∈ t' ∧ f 0 ≠ v ∧ f 1 ≠ v ∧ f 0 ≠ f 1 ∧ (∀ u ∈ t', u ≠ v → u = f 0 ∨ u = f 1) ∧
      ∀ i < 2, IsShared (orthGraph x) (f i) ↔ i < b := by
    obtain ⟨A, B, hAB, hE⟩ := two_bases hf hv
    have hA : A ∈ basesAt (bases (orthGraph x)) v := by rw [hE]; simp
    have hB : B ∈ basesAt (bases (orthGraph x)) v := by rw [hE]; simp
    obtain ⟨a1, a2⟩ := mem_basesAt.1 hA
    obtain ⟨b1, b2⟩ := mem_basesAt.1 hB
    obtain ⟨a, e, ha, e1, e2, e3, e4, e5, e6, e7⟩ := split_base a1 a2
    obtain ⟨b, f, hb, f1, f2, f3, f4, f5, f6, f7⟩ := split_base b1 b2
    rcases le_total b a with h | h
    · exact ⟨A, B, a, b, e, f, a1, b1, a2, b2, hAB, h, ha, e1, e2, e3, e4, e5, e6, e7, f1, f2, f3, f4, f5, f6, f7⟩
    · exact ⟨B, A, b, a, f, e, b1, a1, b2, a2, hAB.symm, h, hb, f1, f2, f3, f4, f5, f6, f7, e1, e2, e3, e4, e5, e6, e7⟩
  have hc := mem_bases.1 ht
  have hc' := mem_bases.1 ht'
  have two : basesAt (bases (orthGraph x)) v = {t, t'} := by
    have h2 : numBases (orthGraph x) v = 2 := by rw [numBases_eq hf, ite_eq_left hv]
    symm
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair htt]; exact h2.le)
    intro s hs
    rw [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    exacts [mem_basesAt.2 ⟨ht, hvt⟩, mem_basesAt.2 ⟨ht', hvt'⟩]
  have eT : ∀ i < 2, e i ∈ t ∧ e i ≠ v := by intro i hi; interval_cases i; exacts [⟨e0t, e0v⟩, ⟨e1t, e1v⟩]
  have fT : ∀ i < 2, f i ∈ t' ∧ f i ≠ v := by intro i hi; interval_cases i; exacts [⟨f0t, f0v⟩, ⟨f1t, f1v⟩]
  have eN : ∀ i < 2, e i ∉ t' := fun i hi h' =>
    htt (base_unique (noSq hx) ht ht' (eT i hi).2.symm hvt (eT i hi).1 hvt' h')
  have fN : ∀ i < 2, f i ∉ t := fun i hi h' =>
    htt (base_unique (noSq hx) ht ht' (fT i hi).2.symm hvt h' hvt' (fT i hi).1)
  have ef : ∀ i < 2, ∀ j < 2, e i ≠ f j := fun i hi j hj h => eN i hi (h ▸ (fT j hj).1)
  have eI : ∀ i < 2, ∀ j < 2, e i = e j → i = j := by
    intro i hi j hj h
    interval_cases i <;> interval_cases j <;> first | rfl | exact absurd h e01 | exact absurd h.symm e01
  have fI : ∀ i < 2, ∀ j < 2, f i = f j → i = j := by
    intro i hi j hj h
    interval_cases i <;> interval_cases j <;> first | rfl | exact absurd h f01 | exact absurd h.symm f01
  have eA : ∀ i < 2, (orthGraph x).Adj v (e i) := fun i hi => adj_of ht hvt (eT i hi).1 (eT i hi).2.symm
  have fA : ∀ i < 2, (orthGraph x).Adj v (f i) := fun i hi => adj_of ht' hvt' (fT i hi).1 (fT i hi).2.symm
  have hp : ∀ i, Partner (orthGraph x) v (g i).1 := fun i => mem_par.1 (g i).2
  have pe : ∀ k, ∀ i < 2, (g k).1 ≠ e i := fun k i hi h' => (partner_iff.1 (hp k)).2 ⟨t, ht, hvt, h' ▸ (eT i hi).1⟩
  have pf : ∀ k, ∀ i < 2, (g k).1 ≠ f i := fun k i hi h' => (partner_iff.1 (hp k)).2 ⟨t', ht', hvt', h' ▸ (fT i hi).1⟩
  -- the mates
  have hmates : mates (orthGraph x) v = {e 0, e 1, f 0, f 1} := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hu
      obtain ⟨huv, s, hs, hvs, hus⟩ := mate_base hu
      have hsm : s ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [two, Finset.mem_insert, Finset.mem_singleton] at hsm
      rcases hsm with rfl | rfl
      · rcases eall u hus huv with h | h <;> simp [h]
      · rcases fall u hus huv with h | h <;> simp [h]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [mem_mates_of ht hvt e0t e0v, mem_mates_of ht hvt e1t e1v, mem_mates_of ht' hvt' f0t f0v,
        mem_mates_of ht' hvt' f1t f1v]
  have sum4 : ∀ φ : V → ℝ, ∑ u ∈ mates (orthGraph x) v, φ u = φ (e 0) + φ (e 1) + (φ (f 0) + φ (f 1)) := by
    intro φ
    rw [hmates, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair f01]
    · ring
    · simp [ef 1 (by norm_num) 0 (by norm_num), ef 1 (by norm_num) 1 (by norm_num)]
    · simp [e01, ef 0 (by norm_num) 0 (by norm_num), ef 0 (by norm_num) 1 (by norm_num)]
  have hb2 : b ≤ 2 := hba.trans ha2
  have hab : a + b = zz (orthGraph x) v := by
    have h1 : (zz (orthGraph x) v : ℝ) = ∑ u ∈ mates (orthGraph x) v, if IsShared (orthGraph x) u then (1 : ℝ) else 0 := by
      rw [zz, Finset.card_filter]; push_cast; rfl
    rw [sum4, if_congr (esh 0 (by norm_num)) rfl rfl, if_congr (esh 1 (by norm_num)) rfl rfl,
      if_congr (fsh 0 (by norm_num)) rfl rfl, if_congr (fsh 1 (by norm_num)) rfl rfl, sum_lt ha2, sum_lt hb2] at h1
    have h2 : ((a + b : ℕ) : ℝ) = zz (orthGraph x) v := by push_cast; linarith
    exact_mod_cast h2
  refine ⟨a, b, hba, ha2, hab, ?_, ?_⟩
  · constructor
    · intro h2
      refine ⟨t, ht, hvt, fun u hu => ?_⟩
      by_cases huv : u = v
      · rw [huv]; exact hv
      · rcases eall u hu huv with rfl | rfl
        exacts [(esh 0 (by norm_num)).2 (by omega), (esh 1 (by norm_num)).2 (by omega)]
    · rintro ⟨s, hs, hvs, hall⟩
      have hsm : s ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [two, Finset.mem_insert, Finset.mem_singleton] at hsm
      rcases hsm with rfl | rfl
      · have := (esh 1 (by norm_num)).1 (hall _ e1t); omega
      · have := (fsh 1 (by norm_num)).1 (hall _ f1t); omega
  intro ρ cap h ω r hω hrat hres
  -- azimuths
  obtain ⟨u, w1, w2, ang, A, a0, a1, a2⟩ : ∃ u w1 w2 ang, Azi x v u w1 w2 ang ∧ ang (e 0) = 0 ∧
      ang (e 1) = Real.pi / 2 ∧ ang (f 1) = ang (f 0) + Real.pi / 2 := by
    obtain ⟨u, w1, w2, ang, A, ang0⟩ := exists_azi h0 hc hvt e0t e0v
    have A1 := azi_update hx A hc hvt e0t e1t e0v e1v e01
    have A2 := azi_update hx A1 hc' hvt' f0t f1t f0v f1v f01
    refine ⟨u, w1, w2, _, A2, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (ef 0 (by norm_num) 1 (by norm_num)), Function.update_of_ne e01, ang0]
    · rw [Function.update_of_ne (ef 1 (by norm_num) 1 (by norm_num)), Function.update_self, ang0, zero_add]
    · rw [Function.update_self, Function.update_of_ne f01]
  obtain ⟨α, hα⟩ : ∃ α, α = ang (f 0) := ⟨_, rfl⟩
  have ange : ∀ i < 2, ang (e i) = (i : ℝ) * (Real.pi / 2) := by
    intro i hi; interval_cases i
    · simp [a0]
    · simp [a1]
  have angf : ∀ i < 2, ang (f i) = α + (i : ℝ) * (Real.pi / 2) := by
    intro i hi; interval_cases i
    · simp [hα]
    · simp [a2, hα]
  obtain ⟨M, hM, hMa, hle⟩ := h u w1 w2 A.frame α fun i => ang (g i).1
  have oe : ∀ i < 2, ⟪x v, x (e i)⟫_ℝ = 0 := fun i hi => (eA i hi).2
  have of : ∀ i < 2, ⟪x v, x (f i)⟫_ℝ = 0 := fun i hi => (fA i hi).2
  -- the blockers
  let G : Blk a b m → V := Sum.elim (Sum.elim (fun i => e i) fun j => f j) fun i => (g i).1
  have li : ∀ i : Fin a, (i : ℕ) < 2 := fun i => i.2.trans_le ha2
  have lj : ∀ i : Fin b, (i : ℕ) < 2 := fun i => i.2.trans_le hb2
  have hGang : ∀ k, ang (G k) = azi a b α (fun i => ang (g i).1) k := by
    rintro ((i | i) | i)
    exacts [ange i (li i), angf i (lj i), rfl]
  have shE : ∀ i : Fin a, IsShared (orthGraph x) (e i) := fun i => (esh i (li i)).2 i.2
  have shF : ∀ i : Fin b, IsShared (orthGraph x) (f i) := fun i => (fsh i (lj i)).2 i.2
  have hGN : ∀ k, G k ∈ Nb x v := by
    rintro ((i | i) | i) <;> rw [mem_Nb, blocks_iff]
    · exact Or.inr ⟨eA i (li i), hv, shE i⟩
    · exact Or.inr ⟨fA i (lj i), hv, shF i⟩
    · exact Or.inl (hp i)
  have hGinj : Function.Injective G := by
    rintro ((i | i) | i) ((j | j) | j) h'
    · rw [Fin.ext (eI i (li i) j (li j) h')]
    · exact absurd h' (ef i (li i) j (lj j))
    · exact absurd h'.symm (pe j i (li i))
    · exact absurd h'.symm (ef j (li j) i (lj i))
    · rw [Fin.ext (fI i (lj i) j (lj j) h')]
    · exact absurd h'.symm (pf j i (lj i))
    · exact absurd h' (pe i j (li j))
    · exact absurd h' (pf i j (lj j))
    · congr 1; exact g.injective (Subtype.ext h')
  have hGsurj : ∀ u, Blocks (orthGraph x) (bases (orthGraph x)) v u → ∃ k, G k = u := by
    intro u hu
    by_cases hp' : Partner (orthGraph x) v u
    · exact ⟨Sum.inr (g.symm ⟨u, by simpa [partners] using hp'⟩), by simp [G]⟩
    · rcases blocks_iff.1 hu with h1 | ⟨h1, -, h3⟩
      · exact absurd h1 hp'
      · have hum : u ∈ mates (orthGraph x) v := by
          simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, hp'⟩
        rw [hmates] at hum
        simp only [Finset.mem_insert, Finset.mem_singleton] at hum
        rcases hum with rfl | rfl | rfl | rfl
        · exact ⟨Sum.inl (Sum.inl ⟨0, (esh 0 (by norm_num)).1 h3⟩), rfl⟩
        · exact ⟨Sum.inl (Sum.inl ⟨1, (esh 1 (by norm_num)).1 h3⟩), rfl⟩
        · exact ⟨Sum.inl (Sum.inr ⟨0, (fsh 0 (by norm_num)).1 h3⟩), rfl⟩
        · exact ⟨Sum.inl (Sum.inr ⟨1, (fsh 1 (by norm_num)).1 h3⟩), rfl⟩
  have hNbsum : ∀ φ : V → ℝ, ∑ y ∈ Nb x v, φ y = (∑ i : Fin a, φ (e i) + ∑ i : Fin b, φ (f i)) + ∑ i, φ (g i).1 := by
    intro φ
    have : Nb x v = Finset.univ.map ⟨G, hGinj⟩ := by
      ext u
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      exact ⟨fun hu => hGsurj u (mem_Nb.1 hu), fun ⟨k, hk⟩ => hk ▸ hGN k⟩
    rw [this, Finset.sum_map, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  -- the turns
  have horth : ∀ k k', k ≠ k' → (∀ i j, (k, k') ≠ (.inl (.inl i), .inl (.inl j))) →
      (∀ i j, (k, k') ≠ (.inl (.inr i), .inl (.inr j))) → ⟪x (G k), x (G k')⟫_ℝ ≠ 0 := by
    intro k k' hkk h1 h2 h3
    have huw : (orthGraph x).Adj (G k) (G k') := ⟨hGinj.ne hkk, h3⟩
    have cr : ∀ i < 2, ∀ j < 2, ¬(orthGraph x).Adj (e i) (f j) := by
      intro i hi j hj hh
      exact fN j hj (mem_of_two (noSq hx) ht hvt (eT i hi).1 (eT i hi).2.symm (fA j hj).symm hh.symm)
    rcases k with (i | i) | i
    · rcases k' with (j | j) | j
      · exact h1 i j rfl
      · exact cr i (li i) j (lj j) huw
      · exact (hp j).2 ⟨_, eA i (li i), huw.symm⟩
    · rcases k' with (j | j) | j
      · exact cr j (li j) i (lj i) huw.symm
      · exact h2 i j rfl
      · exact (hp j).2 ⟨_, fA i (lj i), huw.symm⟩
    · exact (hp i).2 ⟨_, (mem_Nb.1 (hGN k')).1, huw⟩
  obtain ⟨M', hM', hgain⟩ : ∃ M' : Finset (V × V), GoodM x v M' ∧
      ∀ f : V × V → ℝ, ∑ p ∈ M', f p = ∑ p ∈ M, f (G p.1, G p.2) := by
    have inj : Function.Injective (Prod.map G G) := hGinj.prodMap hGinj
    refine ⟨M.image (Prod.map G G), ⟨⟨?_, ?_⟩, ?_⟩, fun f => ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨blocker_eligible hx hf (hGN _), blocker_eligible hx hf (hGN _), hGinj.ne (hM.1 q hq),
        horth _ _ (hM.1 q hq) (hMa q hq).1 (hMa q hq).2⟩
    · intro p hp p' hp' hpp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨h1, h2, h3, h4⟩ := hM.2 q hq q' hq' fun e => hpp (by rw [e])
      exact ⟨hGinj.ne h1, hGinj.ne h2, hGinj.ne h3, hGinj.ne h4⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨hGN _, hGN _⟩
    · rw [Finset.sum_image fun _ _ _ _ h => inj h]; rfl
  refine ⟨M', hM', ?_⟩
  have sumg : ∀ f : V → ℝ, ∑ u ∈ partners (orthGraph x) v, f u = ∑ i, f (g i).1 := by
    intro f
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp g fun u => f u.1).symm
  have Fe : ∀ i < 2, F2 (ang (e i) - ang (f 0)) = F2 α := by
    intro i hi
    rw [ange i hi, ← hα, show (i : ℝ) * (Real.pi / 2) - α = -α + i * (Real.pi / 2) by ring, F2_quarter, F2_neg]
  have Ff : ∀ i < 2, F2 (ang (f i) - ang (e 0)) = F2 α := by
    intro i hi
    rw [angf i hi, a0, sub_zero, F2_quarter]
  -- the event
  have h1 : PatternRule.dir.real (BeatB (orthGraph x) (bases (orthGraph x)) x ω v) ≤
      PatternRule.dir.real (WLoss u w1 w2 ![0, α] (azi a b α fun i => ang (g i).1)
        (rat a b (fun i => decide (IsShared (orthGraph x) (g i).1)) ρ)) := by
    refine measureReal_mono ?_
    convert A.beat_sub h0 bases_ok hω ![0, α] ?_ G hGsurj using 1
    · congr 1
      · funext k; exact (hGang k).symm
      · funext k
        rcases k with (i | i) | i
        · rw [hrat, ite_eq_left (show IsShared (orthGraph x) (G (Sum.inl (Sum.inl i))) from shE i)]; rfl
        · rw [hrat, ite_eq_left (show IsShared (orthGraph x) (G (Sum.inl (Sum.inr i))) from shF i)]; rfl
        · rw [hrat]; simp [rat, G]
    · intro s hs hvs
      have : s ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [two, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨0, e 0, e0t, e0v, a0.symm⟩
      · exact ⟨1, f 0, f0t, f0v, hα⟩
  -- the penalties
  have h2 : ∑ y ∈ Nb x v, pD x (bases (orthGraph x)) v y ≤
      ((a : ℝ) + b) * pen α + ∑ i, min (pen (ang (g i).1)) (pen (ang (g i).1 - α)) := by
    rw [hNbsum]
    have k1 : ∑ i : Fin a, pD x (bases (orthGraph x)) v (e i) ≤ a * pen α := by
      refine (Finset.sum_le_card_nsmul _ _ (pen α) fun i _ => ?_).trans (by simp)
      refine pD_le_pen ?_
      have := D_le (x := x) ht' hvt' (eN i (li i)) f0t f0v
      rwa [A.cosTwoSq_eq h0 (oe i (li i)) (of 0 (by norm_num)), Fe i (li i)] at this
    have k2 : ∑ i : Fin b, pD x (bases (orthGraph x)) v (f i) ≤ b * pen α := by
      refine (Finset.sum_le_card_nsmul _ _ (pen α) fun i _ => ?_).trans (by simp)
      refine pD_le_pen ?_
      have := D_le (x := x) ht hvt (fN i (lj i)) e0t e0v
      rwa [A.cosTwoSq_eq h0 (of i (lj i)) (oe 0 (by norm_num)), Ff i (lj i)] at this
    have k3 : ∑ i, pD x (bases (orthGraph x)) v (g i).1 ≤ ∑ i, min (pen (ang (g i).1)) (pen (ang (g i).1 - α)) := by
      refine Finset.sum_le_sum fun i _ => le_min ?_ ?_
      · refine pD_le_pen ?_
        have := D_le (x := x) ht hvt (fun h => (partner_iff.1 (hp i)).2 ⟨t, ht, hvt, h⟩) e0t e0v
        rwa [A.cosTwoSq_eq h0 (hp i).1.2 (oe 0 (by norm_num)), a0, sub_zero] at this
      · refine pD_le_pen ?_
        have := D_le (x := x) ht' hvt' (fun h => (partner_iff.1 (hp i)).2 ⟨t', ht', hvt', h⟩) f0t f0v
        rwa [A.cosTwoSq_eq h0 (hp i).1.2 (of 0 (by norm_num)), ← hα] at this
    linarith
  -- the values at the ends
  have X1 : ∀ y, ⟪x v, x y⟫_ℝ = 0 → Fend x t v y = F2 (ang y) := fun y hy => by
    rw [Fend_eq h0 hc hvt e0t e0v hy, A.cosTwoSq_eq h0 hy (oe 0 (by norm_num)), a0, sub_zero]
  have X2 : ∀ y, ⟪x v, x y⟫_ℝ = 0 → Fend x t' v y = F2 (ang y - α) := fun y hy => by
    rw [Fend_eq h0 hc' hvt' f0t f0v hy, A.cosTwoSq_eq h0 hy (of 0 (by norm_num)), hα]
  -- the contacts
  have fe : ∀ i < 2, (free x t (e i) : ℝ) = 0 ∧ (free x t' (e i) : ℝ) = if i < a then 1 else 0 := by
    intro i hi
    refine ⟨by rw [free_self (eT i hi).1]; simp, ?_⟩
    have := free_mate hx ht ht' hvt hvt' htt (eT i hi).1 (eT i hi).2
    rw [numBases_eq hf, if_congr (esh i hi) rfl rfl] at this
    split_ifs at this ⊢
    · have : free x t' (e i) = 1 := by omega
      rw [this]; simp
    · have : free x t' (e i) = 0 := by omega
      rw [this]; simp
  have ff : ∀ i < 2, (free x t' (f i) : ℝ) = 0 ∧ (free x t (f i) : ℝ) = if i < b then 1 else 0 := by
    intro i hi
    refine ⟨by rw [free_self (fT i hi).1]; simp, ?_⟩
    have := free_mate hx ht' ht hvt' hvt htt.symm (fT i hi).1 (fT i hi).2
    rw [numBases_eq hf, if_congr (fsh i hi) rfl rfl] at this
    split_ifs at this ⊢
    · have : free x t (f i) = 1 := by omega
      rw [this]; simp
    · have : free x t (f i) = 0 := by omega
      rw [this]; simp
  have h3 : con x (bases (orthGraph x)) v = ((a : ℝ) + b) * jc (F2 α) +
      ∑ i, (if decide (IsShared (orthGraph x) (g i).1) = true then 2 else 1) *
        (jc (F2 (ang (g i).1)) + jc (F2 (ang (g i).1 - α))) := by
    rw [con, conG_eq h0, two, Finset.sum_pair htt, sum_adj, sum_adj, sumg, sumg, sum4, sum4]
    rw [(fe 0 (by norm_num)).1, (fe 1 (by norm_num)).1, (fe 0 (by norm_num)).2, (fe 1 (by norm_num)).2,
      (ff 0 (by norm_num)).1, (ff 1 (by norm_num)).1, (ff 0 (by norm_num)).2, (ff 1 (by norm_num)).2]
    have q1 : ∀ i < 2, Fend x t' v (e i) = F2 α := fun i hi => by
      have := Fe i hi; rw [← hα] at this; rw [X2 _ (oe i hi), this]
    have q2 : ∀ i < 2, Fend x t v (f i) = F2 α := fun i hi => by
      have := Ff i hi; rw [a0, sub_zero] at this; rw [X1 _ (of i hi), this]
    rw [q1 0 (by norm_num), q1 1 (by norm_num), q2 0 (by norm_num), q2 1 (by norm_num)]
    have sa := sum_lt ha2 (jc (F2 α))
    have sb := sum_lt hb2 (jc (F2 α))
    simp only [mul_add, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, zero_add, add_zero, add_mul] at sa sb ⊢
    have e1 : ∀ i, (free x t (g i).1 : ℝ) * jc (Fend x t v (g i).1) =
        if decide (IsShared (orthGraph x) (g i).1) = true then 2 * jc (F2 (ang (g i).1)) else jc (F2 (ang (g i).1)) := by
      intro i
      rw [free_partner hx (hp i) ht hvt, X1 _ (hp i).1.2, numBases_ite hf]
      by_cases hs : IsShared (orthGraph x) (g i).1 <;> simp [hs]
    have e2 : ∀ i, (free x t' (g i).1 : ℝ) * jc (Fend x t' v (g i).1) =
        if decide (IsShared (orthGraph x) (g i).1) = true then 2 * jc (F2 (ang (g i).1 - α))
          else jc (F2 (ang (g i).1 - α)) := by
      intro i
      rw [free_partner hx (hp i) ht' hvt', X2 _ (hp i).1.2, numBases_ite hf]
      by_cases hs : IsShared (orthGraph x) (g i).1 <;> simp [hs]
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i]
    linarith
  have h4 : sh x (bases (orthGraph x)) v = js (F2 α) := by
    have : {B ∈ bases (orthGraph x) | v ∈ B} = {t, t'} := by rw [← two]; rfl
    have h2 : ({t, t'} : Finset (Finset V)).powersetCard 2 = {{t, t'}} := by
      rw [← Finset.card_pair htt, Finset.powersetCard_self]
    rw [sh, this, h2, Finset.sum_singleton, JS_pair htt, Jp_shared h0 hc hc' hvt hvt' e0t f0t e0v f0v,
      A.cosTwoSq_eq h0 (oe 0 (by norm_num)) (of 0 (by norm_num)), Fe 0 (by norm_num)]
  have h5 : ∑ y ∈ Nb x v, max 0 (18000 * pD x (bases (orthGraph x)) v y - r v y) =
      18000 * ∑ y ∈ Nb x v, pD x (bases (orthGraph x)) v y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hres, sub_zero, max_eq_right (mul_nonneg (by norm_num) (pD_nonneg _ _))]
  have h6 : ∑ p ∈ M', max 0 (18000 * rw' x p.1 p.2 - r v p.1 - r v p.2) =
      18000 * ∑ p ∈ M, rew (azi a b α (fun i => ang (g i).1) p.1) (azi a b α (fun i => ang (g i).1) p.2) := by
    rw [hgain, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have orth : ∀ k, ⟪x v, x (G k)⟫_ℝ = 0 := fun k => (mem_Nb.1 (hGN k)).1.2
    rw [hres, hres, sub_zero, sub_zero, rw_eq hx A (orth _) (orth _), hGang, hGang,
      max_eq_right (mul_nonneg (by norm_num) (show (0 : ℝ) ≤ rew _ _ from le_max_left _ _))]
  -- the deductions
  have h7 : ∑ y ∈ partners (orthGraph x) v, dv x v y =
      ∑ i, ded (decide (a + b + m + cnt (fun i => decide (IsShared (orthGraph x) (g i).1)) = 4))
        (decide (IsShared (orthGraph x) (g i).1)) (F2 (ang (g i).1)) (F2 (ang (g i).1 - α)) := by
    have hk : a + b + m + cnt (fun i => decide (IsShared (orthGraph x) (g i).1)) = kk (orthGraph x) v := by
      have h1 : cnt (fun i => decide (IsShared (orthGraph x) (g i).1)) = qq (orthGraph x) v := by
        unfold cnt qq
        refine Finset.card_bij (fun i _ => (g i).1) (fun i hi => Finset.mem_filter.2 ⟨(g i).2, by simpa using hi⟩)
          (fun i _ j _ h => g.injective (Subtype.ext h)) fun u hu => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
        exact ⟨g.symm ⟨u, h1⟩, by simp [h2], by simp⟩
      have h2 : m = mm (orthGraph x) v := by
        have := Fintype.card_congr g
        rwa [Fintype.card_fin, Fintype.card_coe] at this
      rw [h1, h2, hab]; rfl
    rw [sumg, hk]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : sm x v (g i).1 = F2 (ang (g i).1) + F2 (ang (g i).1 - α) := by
      rw [sm, two, Finset.sum_pair htt, X1 _ (hp i).1.2, X2 _ (hp i).1.2]
    have e2 : sd x v (g i).1 = (F2 (ang (g i).1) - F2 (ang (g i).1 - α)) ^ 2 := by
      rw [sd, e1, two, Finset.sum_pair htt, X1 _ (hp i).1.2, X2 _ (hp i).1.2]; ring
    rw [dv, ite_eq_left hv, e1, e2, ded]
    by_cases hs : IsShared (orthGraph x) (g i).1 <;> by_cases hk4 : kk (orthGraph x) v = 4 <;> simp [hs, hk4]
  unfold costS cost
  rw [h5, h6, h3, h4, h7]
  linarith [h1, h2]

end

local notation "𝔾" => orthGraph x

/-- The bound for the cost of the centre `v`: the table of 040d, and 614000 for four centre mates. -/
noncomputable def capW (x : V → E) (v : V) : ℝ := if zz (orthGraph x) v = 4 then 614000 else capV x v

/-- **(2) with the tables and the transfers**, for any marks `Q` and any bounds `cp` for the private rays that go with them. -/
theorem total_raw_of (S : Flat11 x) (hC : CentreTable) {cp : ℕ → ℕ → ℝ} {Q : V → V → Bool}
    (hQ : ∀ v u, Q v u = true → ¬IsShared 𝔾 v ∧ ¬IsShared 𝔾 u ∧ Partner 𝔾 v u ∧ 3 ≤ mm 𝔾 v + qq 𝔾 v)
    (hpriv : ∀ v, ¬IsShared 𝔾 v → (∀ u, Partner 𝔾 v u → Q u v = true → ¬IsShared 𝔾 u ∧ mm 𝔾 v + qq 𝔾 v ≤ 4) →
      ∀ ω r : V → V → ℝ, (∀ a b, 0 < ω a b) → (∀ u, Partner 𝔾 v u → ω u v / ω v u = lratio (kd x u) (Q v u) (Q u v)) →
      (∀ u, Partner 𝔾 v u → r v u = lres (kd x u) (Q v u) (Q u v)) →
      ∃ M, GoodM x v M ∧ costS x ω r v M + ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kd x u) (Q v u) (Q u v) ≤ cp (mm 𝔾 v) (qq 𝔾 v)) :
    10 ^ 7 ≤ ∑ v ∈ Sh 𝔾, capW x v
      + ∑ v with ¬IsShared 𝔾 v, (cp (mm 𝔾 v) (qq 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ))
      + 15850 * (untouched x (bases 𝔾) : ℝ) + 86625 := by
  have qf : ∀ v u, IsShared 𝔾 v ∨ IsShared 𝔾 u → Q v u = false := by
    intro v u h
    by_contra hn
    obtain ⟨h1, h2, -⟩ := hQ v u (by simpa using hn)
    exact h.elim h1 h2
  -- every ray
  have key : ∀ v, ∃ M, GoodM x v M ∧ costS x (wt x Q) (rs Q) v M ≤
      if IsShared 𝔾 v then capW x v
      else cp (mm 𝔾 v) (qq 𝔾 v) - ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kd x u) (Q v u) (Q u v) := by
    intro v
    split_ifs with hv
    · obtain ⟨g⟩ := listing (x := x) v
      obtain ⟨a, b, hba, ha2, hab, htri, hcost⟩ := cost_centre S.rays S.flat hv g
      have h : CentreBound a b (fun i => decide (IsShared 𝔾 (g i).1)) (cratio (kk 𝔾 v)) (capW x v) := by
        by_cases hb1 : b ≤ 1
        · have h := hC a b (mm 𝔾 v) (fun i => decide (IsShared 𝔾 (g i).1)) hb1 hba ha2
            (by rw [cnt_eq, hab]; exact S.kk_centre hv)
          rw [cnt_eq, hab, ← capV_eq hba hb1 ha2 hab htri] at h
          rw [capW, ite_eq_right (by omega)]
          exact h
        · obtain rfl : a = 2 := by omega
          obtain rfl : b = 2 := by omega
          rw [capW, ite_eq_left hab.symm]
          have hk := S.kk_centre hv
          have h0 : mm 𝔾 v = 0 := by unfold kk at hk; omega
          revert g
          rw [h0]
          intro g _
          exact two_two hC _ _
      refine hcost h (wt_pos Q) (fun u => ?_) fun u => ?_
      · by_cases hu : IsShared 𝔾 u
        · simp [wt, hu, hv]
        · simp [wt, hu, hv, qf u v (Or.inr hv), kk]
      · simp [rs, qf v u (Or.inl hv)]
    · have h0 : ∀ u, Partner 𝔾 v u → Q u v = true → ¬IsShared 𝔾 u ∧ mm 𝔾 v + qq 𝔾 v ≤ 4 := by
        intro u hu hq
        have h := hQ u v hq
        have h5 : kk 𝔾 v = zz 𝔾 v + mm 𝔾 v + qq 𝔾 v := rfl
        have h6 : kk 𝔾 u = zz 𝔾 u + mm 𝔾 u + qq 𝔾 u := rfl
        have := S.pair hu
        exact ⟨h.1, by have := h.2.2.2; omega⟩
      have hr : ∀ u, Partner 𝔾 v u → wt x Q u v / wt x Q v u = lratio (kd x u) (Q v u) (Q u v) := by
        intro u hu
        by_cases hs : IsShared 𝔾 u
        · by_cases hk : kk 𝔾 u ≤ 3 <;> simp [wt, hs, hv, kd, hk, lratio, cratio, qf v u (Or.inr hs)]
        · rw [kd_priv hs]
          rcases h1 : Q v u <;> rcases h2 : Q u v <;> norm_num [wt, hs, hv, h1, h2, lratio]
      have hs : ∀ u, Partner 𝔾 v u → rs Q v u = lres (kd x u) (Q v u) (Q u v) := by
        intro u hu
        by_cases hs : IsShared 𝔾 u
        · by_cases hk : kk 𝔾 u ≤ 3 <;> simp [rs, hs, kd, hk, lres, qf v u (Or.inr hs)]
        · rw [kd_priv hs]
          rcases h1 : Q v u <;> rcases h2 : Q u v <;> simp [rs, h1, h2, lres]
      obtain ⟨M, h1, h2⟩ := hpriv v hv h0 (wt x Q) (rs Q) (wt_pos Q) hr hs
      exact ⟨M, h1, by linarith⟩
  choose M hM hle using key
  have h1 := shares_ge_one_b (G := 𝔾) (T := bases 𝔾) (wt_pos (x := x) Q)
    ⟨S.ks.ne_zero, fun _ _ h => h.2⟩ S.ks.uncol fun t ht => mem_bases.1 ht
  have h2 := reserve_scaled_L (K := 18000) (by norm_num) bound_042c (by norm_num)
    (harmonic_corr S.rays bases_ok) S.rays bases_ok (Nb x) (fun v y => by
    rw [mem_Nb, mem_Nb]; exact ⟨Blocks.symm, Blocks.symm⟩) (rs Q)
    (fun v y => by unfold rs; exact if_congr and_comm rfl rfl) M (fun v => (hM v).1) (fun v => (hM v).2)
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hle v
  rw [S.eleven] at h2
  have h2' := sum_dv_le S.rays S.flat
  have e : ∑ v, costS x (wt x Q) (rs Q) v (M v) =
      10 ^ 7 * ∑ v, PatternRule.dir.real (BeatB 𝔾 (bases 𝔾) x (wt x Q) v)
      - ∑ v, (∑ p ∈ M v, max 0 (18000 * rw' x p.1 p.2 - rs Q v p.1 - rs Q v p.2)
        - ∑ y ∈ Nb x v, max 0 (18000 * pD x (bases 𝔾) v y - rs Q v y)
        - 18000 * (1 / 6) * (con x (bases 𝔾) v + sh x (bases 𝔾) v - corr x (bases 𝔾) v))
      + (3000 * ∑ v, corr x (bases 𝔾) v - ∑ v, ∑ u ∈ partners 𝔾 v, dv x v u) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold costS cost; ring
  rw [e, split_sh (x := x) fun v => if IsShared 𝔾 v then _ else _] at h3
  -- the moves
  let f : V → V → ℝ := fun v u =>
    if Q v u = true ∧ Q u v = false then 20644 else if Q v u = false ∧ Q u v = true then -20644 else 0
  have hc := moves_cancel (x := x) f (by
    intro v u; rcases h1 : Q v u <;> rcases h2 : Q u v <;> simp [f, h1, h2])
  have h4 : ∀ v ∈ Finset.univ.filter (fun v => ¬IsShared 𝔾 v),
      (if IsShared 𝔾 v then capW x v
        else cp (mm 𝔾 v) (qq 𝔾 v) - ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kd x u) (Q v u) (Q u v)) ≤
      (cp (mm 𝔾 v) (qq 𝔾 v) + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0)
        + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ)) + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then 0 else f v u) := by
    intro v hv
    have hv := (Finset.mem_filter.1 hv).2
    rw [ite_eq_right hv]
    have h5 : ∀ u ∈ partners 𝔾 v, -lmove (mm 𝔾 v) (kd x u) (Q v u) (Q u v) =
        (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + (if IsShared 𝔾 u then 0 else f v u)
          + (if IsShared 𝔾 u then (if ¬kk 𝔾 u ≤ 3 ∧ ¬2 ≤ mm 𝔾 v then 3100 else 0) else 0) := by
      intro u _
      by_cases hs : IsShared 𝔾 u
      · by_cases hk : kk 𝔾 u ≤ 3
        · simp [kd, hs, hk, lmove, pay]
        · by_cases h2 : 2 ≤ mm 𝔾 v <;> simp [kd, hs, hk, lmove, pay, h2]
      · rw [kd_priv hs]
        rcases h1 : Q v u <;> rcases h2 : Q u v <;> simp [f, h1, h2, hs, lmove]
    have h6 : ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then (if ¬kk 𝔾 u ≤ 3 ∧ ¬2 ≤ mm 𝔾 v then (3100 : ℝ) else 0) else 0) ≤
        3100 * ((2 - mm 𝔾 v : ℕ) : ℝ) := by
      by_cases h2 : 2 ≤ mm 𝔾 v
      · refine le_trans (le_of_eq (Finset.sum_eq_zero fun u _ => by simp [h2])) (by positivity)
      · have a : ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then (if ¬kk 𝔾 u ≤ 3 ∧ ¬2 ≤ mm 𝔾 v then (3100 : ℝ) else 0) else 0) ≤
            ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then (3100 : ℝ) else 0) :=
          Finset.sum_le_sum fun u _ => by split_ifs <;> norm_num
        rw [← Finset.sum_filter (s := partners 𝔾 v) (p := IsShared 𝔾) (f := fun _ => (3100 : ℝ)), Finset.sum_const,
          nsmul_eq_mul] at a
        have b := qq_le (G := 𝔾) v
        have c : (qq 𝔾 v : ℝ) ≤ ((2 - mm 𝔾 v : ℕ) : ℝ) := by exact_mod_cast (by omega : qq 𝔾 v ≤ 2 - mm 𝔾 v)
        unfold qq at c
        linarith
    have h7 := Finset.sum_congr rfl h5
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h7
    linarith
  have h5 := Finset.sum_le_sum h4
  rw [Finset.sum_add_distrib, hc] at h5
  have h6 : ∑ v ∈ Sh 𝔾, (if IsShared 𝔾 v then capW x v
        else cp (mm 𝔾 v) (qq 𝔾 v) - ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kd x u) (Q v u) (Q u v)) =
      ∑ v ∈ Sh 𝔾, capW x v :=
    Finset.sum_congr rfl fun v hv => by rw [ite_eq_left (mem_Sh.1 hv)]
  rw [h6] at h3
  push_cast at h2
  linarith

/-- **(2) with the tables and the transfers.** -/
theorem total_raw (S : Flat11 x) (H : LocalBounds) :
    10 ^ 7 ≤ ∑ v ∈ Sh 𝔾, capW x v
      + ∑ v with ¬IsShared 𝔾 v, (MarkedComparisons.capP (mm 𝔾 v) (qq 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ))
      + 15850 * (untouched x (bases 𝔾) : ℝ) + 86625 := by
  obtain ⟨Q, hQ, hpriv⟩ := exists_marks S H.priv
  exact total_raw_of S H.centre hQ (fun v hv h0 ω r => hpriv v hv (fun u => Q u v) ω r h0)

/-- `R = T - 60770 m - 7925 q` with the table `capW`. -/
noncomputable def rw' (x : V → E) (v : V) : ℝ :=
  capW x v + ((mm (orthGraph x) v : ℝ) - qq (orthGraph x) v) * pay (kk (orthGraph x) v)
    - 60770 * mm (orthGraph x) v - 7925 * qq (orthGraph x) v

/-- **(3), counted**: `r` private rays, `w` centres, `E` extra pairs. -/
theorem total_count (S : Flat11 x) (H : LocalBounds) {r w : ℕ} (hr : numPrivate 𝔾 = r) (hw : (Sh 𝔾).card = w) :
    (10 : ℝ) ^ 7 ≤ r * 289060 + 44920 * (2 * (numExtra 𝔾 : ℝ) - 2 * r) + 15850 * (55 - w - numExtra 𝔾) + 86625
      + ∑ v ∈ Sh 𝔾, rw' x v - 7925 * ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) + 5720 * ((mid 𝔾).card : ℝ)
      - 88940 * lack 𝔾 := by
  have h := total_raw S H
  have hE : ∑ v, (mm 𝔾 v : ℝ) = 2 * numExtra 𝔾 := by exact_mod_cast sum_mm (G := 𝔾)
  have hQ : ∑ v, (qq 𝔾 v : ℝ) = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) := by
    have e1 : ∀ v, (qq 𝔾 v : ℝ) = ∑ u ∈ Sh 𝔾, if Partner 𝔾 v u then 1 else 0 := by
      intro v
      rw [Finset.sum_boole]
      congr 1; unfold qq; congr 1; ext u; simp only [Finset.mem_filter, mem_par, mem_Sh]; tauto
    have e2 : ∀ u, (mm 𝔾 u : ℝ) = ∑ v, if Partner 𝔾 v u then 1 else 0 := by
      intro u
      rw [Finset.sum_boole]
      congr 1; unfold mm; congr 1; ext v; simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨partner_symm, partner_symm⟩
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_comm, Finset.sum_congr rfl fun u _ => (e2 u).symm]
  have hmq : ∀ v, mq x v = mm 𝔾 v + qq 𝔾 v := mq_eq S.flat
  -- the private rays
  have hp : ∑ v with ¬IsShared 𝔾 v, (MarkedComparisons.capP (mm 𝔾 v) (qq 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ)) ≤
      r * 289060 + 44920 * (∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) - 2 * r) - 88940 * lack 𝔾 + 5720 * (mid 𝔾).card
      + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * pay (kk 𝔾 u) := by
    have h1 : ∀ v ∈ Finset.univ.filter (fun v => ¬IsShared 𝔾 v), (MarkedComparisons.capP (mm 𝔾 v) (qq 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ)) ≤
        289060 + 44920 * ((mm 𝔾 v : ℝ) - 2) - 88940 * ((2 - mm 𝔾 v : ℕ) : ℝ)
          + (if mm 𝔾 v = 3 ∧ qq 𝔾 v = 2 then 5720 else 0)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) := by
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      have hk := S.kk_private hv
      have := capP_le (qq_le (G := 𝔾) v) (by unfold kk at hk; omega)
      linarith
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    have hc : ((Finset.univ.filter fun v => ¬IsShared 𝔾 v).card : ℝ) = r := by rw [← hr]; rfl
    have hm : ∑ v with ¬IsShared 𝔾 v, (if mm 𝔾 v = 3 ∧ qq 𝔾 v = 2 then (5720 : ℝ) else 0) = 5720 * (mid 𝔾).card := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter]; rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hm,
      swap_sum fun u => pay (kk 𝔾 u),
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hc, lack]
    push_cast; ring
  -- the centres
  have hg : ∑ v ∈ Sh 𝔾, rw' x v = ∑ v ∈ Sh 𝔾, capW x v
      + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * pay (kk 𝔾 u) - 60770 * ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ)
      - 7925 * ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    rfl
  -- the pairs of bases
  have hU := untouched_eq S
  have hcon : ∑ v, conG x (bases 𝔾) (fun _ _ _ => 1) v =
      2 * ∑ v ∈ Sh 𝔾, mq x v + ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) + ∑ v with ¬IsShared 𝔾 v, mq x v := by
    rw [split_sh (x := x), Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun v hv => by rw [contacts_at S, ite_eq_left (mem_Sh.1 hv)]
    · exact Finset.sum_congr rfl fun v hv => by rw [contacts_at S, ite_eq_right (Finset.mem_filter.1 hv).2]
  have m1 : ∑ v ∈ Sh 𝔾, mq x v = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) + ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => hmq v
  have m2 : ∑ v with ¬IsShared 𝔾 v, mq x v =
      ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) + ∑ v with ¬IsShared 𝔾 v, (qq 𝔾 v : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => hmq v
  rw [split_sh (x := x)] at hE hQ
  rw [hcon, m1, m2] at hU
  rw [hw] at hU
  rw [hg]
  linarith

end ElevenThrough28
