import LineFifty.Rows
import HigherCounts.Main

/-!
# A line with the codes 0, 10, 11, 20, 21 as data, and a system with its bases

The same steps as in `HigherCounts.Data` and `HigherCounts.System`, where the code 21 is excluded
-/

open Classical TriangleRules

namespace LineFifty

open HigherCounts hiding lo mlists check text proved rows slack Good
open NoFourfold (Shared through)
open FlatBudget (sharedIn)
open ReflectedRepairs (cm OfType ex priv surplus pOne)
open BlockedCandidates (far ones saving minT)
open EndPrices (IsShared zz mm qq kk)
open ThreeLoose (numExtra)

/-- What is used about a line. -/
structure Good (L : Bases) : Prop where
  nodup : L.Nodup
  length : L.length = 12
  one_two : ∀ v ∈ List.finRange 29, (thr L v).length = 1 ∨ (thr L v).length = 2
  seven : (cen L).length = 7
  codes : ∀ v ∈ cen L, code L v ∈ [0, 10, 11, 20, 21]
  mates : ∀ v ∈ cen L, zl L v = code L v / 10 + code L v % 10
  triple : ∀ v ∈ cen L, triL L v = decide (code L v / 10 = 2)

section
variable {L : Bases}


variable (D : Good L)
include D

theorem thr_nodup (v : Fin 29) : (thr L v).Nodup := D.nodup.filter _

theorem card_through (v : Fin 29) : (through L.toFinset v).card = (thr L v).length := by
  rw [through_eq]; exact List.toFinset_card_of_nodup (thr_nodup D v)

theorem shared_iff {v : Fin 29} : Shared L.toFinset v ↔ v ∈ cen L := by
  rw [mem_cen]
  have h := D.one_two v (List.mem_finRange v)
  have h2 := card_through D v
  constructor
  · rintro ⟨s, hs, t, ht, st, vs, vt⟩
    have : 1 < (through L.toFinset v).card := Finset.one_lt_card.2 ⟨s, mem_through.2 ⟨by simpa using hs, vs⟩, t, mem_through.2 ⟨by simpa using ht, vt⟩, st⟩
    omega
  · intro h3
    obtain ⟨s, t, st, e⟩ := Finset.card_eq_two.1 (h2.trans h3)
    have hs := mem_through.1 (show s ∈ through L.toFinset v by rw [e]; simp)
    have ht := mem_through.1 (show t ∈ through L.toFinset v by rw [e]; simp)
    exact ⟨s, by simpa using hs.1, t, by simpa using ht.1, st, hs.2, ht.2⟩

theorem flat : FlatBudget.Flat L.toFinset := fun v => by
  have h := D.one_two v (List.mem_finRange v)
  rw [card_through D]; omega

theorem sharedIn_eq (t : Finset (Fin 29)) : sharedIn L.toFinset t = ((cen L).filter fun u => decide (u ∈ t)).toFinset := by
  ext v; simp only [sharedIn, Finset.mem_filter, shared_iff D, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]; tauto

theorem cm_eq (t : Finset (Fin 29)) (v : Fin 29) : cm L.toFinset t v = dig L t v := by
  unfold cm dig
  rw [← List.toFinset_card_of_nodup (cen_nodup.filter _), sharedIn_eq D]
  congr 1; ext u
  simp only [Finset.mem_erase, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  tauto

theorem far_eq (t : Finset (Fin 29)) (v : Fin 29) : far L.toFinset t v = farL L t v := by
  unfold far farL
  rw [← List.sum_toFinset _ ((thr_nodup D v).filter _)]
  refine Finset.sum_congr ?_ fun s _ => cm_eq D s v
  ext s; simp only [through_eq, Finset.mem_erase, List.mem_toFinset, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]; tauto

theorem card_sharedIn (t : Finset (Fin 29)) : (sharedIn L.toFinset t).card = (key L t).1 := by
  rw [sharedIn_eq D, List.toFinset_card_of_nodup (cen_nodup.filter _)]; simp [key, nums]

theorem saving_eq (b : Bool) (G : SimpleGraph (Fin 29)) (t : Finset (Fin 29)) : BlockedCandidates.saving b G L.toFinset t =
    BlockedCandidates.tab b (key L t).1 (key L t).2.1 (key L t).2.2 (BlockedCandidates.ones G L.toFinset t) := by
  have hm : ∀ k, k ∈ nums L t ↔ ∃ v ∈ sharedIn L.toFinset t, k = far L.toFinset t v := fun k => by
    rw [sharedIn_eq D]; simp only [nums, List.mem_map, List.mem_toFinset, far_eq D]
    exact ⟨fun ⟨v, h, e⟩ => ⟨v, h, e.symm⟩, fun ⟨v, h, e⟩ => ⟨v, h, e.symm⟩⟩
  unfold BlockedCandidates.saving
  rw [card_sharedIn D]
  congr 1
  · show _ = BlockedCandidates.lmin (nums L t)
    rw [← BlockedCandidates.Lab.lmin_eq]; congr 1; ext k; exact (hm k).symm
  · show _ = BlockedCandidates.lmax (nums L t)
    have h : ∀ (l : List ℕ) k, BlockedCandidates.lmax l ≤ k ↔ ∀ a ∈ l, a ≤ k := fun l k => by
      induction l with
      | nil => simp [BlockedCandidates.lmax]
      | cons a l ih => simp only [BlockedCandidates.lmax, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp] at *; rw [ih]
    refine eq_of_forall_ge_iff fun k => ?_
    rw [h, Finset.sup_le_iff]
    constructor
    · intro g a ha; obtain ⟨v, hv, rfl⟩ := (hm a).1 ha; exact g v hv
    · intro g v hv; exact g _ ((hm _).2 ⟨v, hv, rfl⟩)

/-- The type of a centre. -/
theorem type (v : Fin 29) (h : v ∈ cen L) : OfType L.toFinset v (code L v / 10) (code L v % 10) ∧ code L v % 10 ≤ code L v / 10 := by
  have h2 := mem_cen.1 h
  obtain ⟨s, t, e⟩ := List.length_eq_two.1 h2
  have hn := thr_nodup D v
  rw [e] at hn
  have st : s ≠ t := by simpa using hn
  have th : through L.toFinset v = {s, t} := by rw [through_eq, e]; simp
  have hc : code L v = 10 * max (dig L s v) (dig L t v) + min (dig L s v) (dig L t v) := by unfold code; rw [e]
  have hl := D.codes v h
  have h3 : max (dig L s v) (dig L t v) = code L v / 10 ∧ min (dig L s v) (dig L t v) = code L v % 10 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    omega
  refine ⟨?_, by omega⟩
  rcases le_total (dig L s v) (dig L t v) with g | g
  · rw [max_eq_right g, min_eq_left g] at h3
    exact ⟨t, s, st.symm, by rw [th]; ext u; simp [or_comm], by rw [cm_eq D]; exact h3.1, by rw [cm_eq D]; exact h3.2⟩
  · rw [max_eq_left g, min_eq_right g] at h3
    exact ⟨s, t, st, by rw [th]; ext u; simp, by rw [cm_eq D]; exact h3.1, by rw [cm_eq D]; exact h3.2⟩

theorem sum_shared {A : Type} [AddCommMonoid A] (f : Fin 29 → A) : ∑ v with Shared L.toFinset v, f v = ((cen L).map f).sum := by
  rw [← List.sum_toFinset _ cen_nodup]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v; simp [shared_iff D]

end
section
variable {L : Bases} {y : Fin 29 → E} (D : Good L) (Y : Sys L y)

local notation "𝔾" => orthGraph y
local notation "𝕋" => List.toFinset L

include D Y

theorem numBases_eq' (v : Fin 29) : EndPrices.numBases 𝔾 v = (thr L v).length := by
  rw [← card_through D v]
  unfold EndPrices.numBases SharedWinner.basesAt through
  rw [Y.eq]

theorem isShared {v : Fin 29} : IsShared 𝔾 v ↔ v ∈ cen L := by
  have h := numBases_eq' D Y v
  have h2 := D.one_two v (List.mem_finRange v)
  unfold EndPrices.numBases at h
  rw [mem_cen]; unfold IsShared SharedWinner.Shared; omega

theorem flat12 : Flat12 y := ⟨Y.ks, fun v => by rw [numBases_eq' D Y]; exact D.one_two v (List.mem_finRange v), by
  rw [Y.eq, List.toFinset_card_of_nodup D.nodup, D.length]⟩

theorem shared_same {v : Fin 29} : Shared 𝕋 v ↔ IsShared 𝔾 v := (shared_iff D).trans (isShared D Y).symm

theorem covered (v : Fin 29) : NoFourfold.Covered 𝕋 v := by
  have h := D.one_two v (List.mem_finRange v)
  have : 0 < (thr L v).length := by omega
  obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos this
  exact ⟨t, by simpa using (mem_thr.1 ht).1, (mem_thr.1 ht).2⟩

theorem ex_eq (v : Fin 29) : ex 𝔾 𝕋 v = mm 𝔾 v := by
  unfold ex mm EndPrices.partners
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [EndPrices.partner_iff, Y.eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, fun ⟨t, ht, a, b⟩ => h2 t ht a b⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun t ht a b => h2 ⟨t, ht, a, b⟩⟩, covered D Y v, covered D Y u⟩

theorem mem_priv' {v : Fin 29} : v ∈ priv 𝕋 ↔ ¬IsShared 𝔾 v := by
  unfold priv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, covered D Y v, shared_same D Y]

theorem sum_priv {A : Type} [AddCommMonoid A] (f : Fin 29 → A) : ∑ v ∈ priv 𝕋, f v = ∑ v with ¬IsShared 𝔾 v, f v :=
  Finset.sum_congr (by ext v; simp [mem_priv' D Y]) fun _ _ => rfl

theorem sum_cen {A : Type} [AddCommMonoid A] (f : Fin 29 → A) : ∑ v ∈ EndpointCaps.Sh 𝔾, f v = ((cen L).map f).sum := by
  rw [← sum_shared D]
  exact Finset.sum_congr (by ext v; simp [EndpointCaps.mem_Sh, shared_same D Y]) fun _ _ => rfl

theorem card_priv : (Finset.univ.filter fun v => ¬IsShared 𝔾 v).card = 22 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 29))) (IsShared 𝔾)
  have h2 := sum_cen D Y fun _ => 1
  rw [Finset.sum_const, smul_eq_mul, mul_one] at h2
  have h3 : ((cen L).map fun _ => 1).sum = 7 := by simp [D.seven]
  have h4 : (EndpointCaps.Sh 𝔾) = Finset.univ.filter (IsShared 𝔾) := by ext v; simp [EndpointCaps.mem_Sh]
  rw [h4, h3] at h2
  rw [h2, Finset.card_univ, Fintype.card_fin] at h1; omega

/-- The numbers `d`, `H`, `D` of the text. -/
theorem numbers (hp : ∀ v, ¬IsShared 𝔾 v → 1 ≤ mm 𝔾 v) :
    (∑ v with ¬IsShared 𝔾 v, mm 𝔾 v) + ((cen L).map (mm 𝔾)).sum = 2 * numExtra 𝔾 ∧
    (∑ v with ¬IsShared 𝔾 v, mm 𝔾 v) + pOne 𝔾 𝕋 = 44 + surplus 𝔾 𝕋 ∧ pOne 𝔾 𝕋 ≤ 22 := by
  have h0 := card_priv D Y
  have e1 : surplus 𝔾 𝕋 = ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v - 2) := by
    unfold surplus; rw [sum_priv D Y]; exact Finset.sum_congr rfl fun v _ => by rw [ex_eq D Y]
  have e2 : pOne 𝔾 𝕋 = ∑ v with ¬IsShared 𝔾 v, if mm 𝔾 v = 1 then 1 else 0 := by
    unfold pOne; rw [Finset.card_filter, sum_priv D Y]; exact Finset.sum_congr rfl fun v _ => by rw [ex_eq D Y]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sum_cen D Y]; exact_mod_cast (sums (flat12 D Y)).1
  · rw [e1, e2, ← Finset.sum_add_distrib]
    have : (44 : ℕ) = ∑ v with ¬IsShared 𝔾 v, 2 := by rw [Finset.sum_const, h0]; rfl
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := hp v (Finset.mem_filter.1 hv).2
    split_ifs <;> omega
  · rw [e2, ← Finset.card_filter]; exact (Finset.card_filter_le _ _).trans h0.le

theorem ones_le (hT : ∀ t ∈ 𝕋, (𝔾).IsNClique 3 t) (b : Bool) {t : Finset (Fin 29)} (ht : t ∈ L) : ones 𝔾 𝕋 t < (slot b (key L t)).length := by
  have h1 : ones 𝔾 𝕋 t + (FlatBudget.sharedIn 𝕋 t).card ≤ t.card := by
    unfold ones FlatBudget.sharedIn
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun v h1 h2 => ?_)]
    · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    · have a := (Finset.mem_filter.1 h1).2.1
      have b := (Finset.mem_filter.1 h2).2
      rw [card_through D] at a
      have := mem_cen.1 ((shared_iff D).1 b); omega
  rw [(hT t (by simpa using ht)).card_eq, card_sharedIn D] at h1
  unfold slot; rw [List.length_map, List.length_range]; omega

/-- The savings are at least the minimum for their number `D` of private rays with `m = 1`. -/
theorem savings (hT : ∀ t ∈ 𝕋, (𝔾).IsNClique 3 t) (b : Bool) (h : pOne 𝔾 𝕋 ≤ 22) : (least b (keysOf L)).getD (pOne 𝔾 𝕋) 0 ≤ ∑ t ∈ 𝕋, saving b 𝔾 𝕋 t := by
  have key : ∀ l : List (Finset (Fin 29)), (∀ t ∈ l, ones 𝔾 𝕋 t < (slot b (key L t)).length) → (l.map (ones 𝔾 𝕋)).sum ≤ 22 →
      (minT 22 (l.map fun t => slot b (HigherCounts.key L t))).getD (l.map (ones 𝔾 𝕋)).sum 0 ≤ (l.map fun t => (slot b (HigherCounts.key L t)).getD (ones 𝔾 𝕋 t) 0).sum := by
    intro l h1 h2
    have g := BlockedCandidates.minT_sound 22 (fun i => slot b (HigherCounts.key L (l.getD i ∅))) (fun i => ones 𝔾 𝕋 (l.getD i ∅)) (List.range l.length)
      (fun c hc => by
        have hc := List.mem_range.1 hc
        rw [List.getD_eq_getElem _ _ hc]; exact h1 _ (List.getElem_mem hc))
    have e : ∀ {A : Type} (f : Finset (Fin 29) → A), (List.range l.length).map (fun i => f (l.getD i ∅)) = l.map f := fun f => by
      refine List.ext_getElem (by simp) fun i a b => ?_
      have hi : i < l.length := by simpa using b
      simp [List.getElem?_eq_getElem hi]
    rw [e (ones 𝔾 𝕋), e fun t => slot b (HigherCounts.key L t), e fun t => (slot b (HigherCounts.key L t)).getD (ones 𝔾 𝕋 t) 0] at g
    exact g h2
  have hs : (L.map (ones 𝔾 𝕋)).sum = pOne 𝔾 𝕋 := by
    rw [← BlockedCandidates.sum_ones, List.sum_toFinset _ D.nodup]
  have hL := fun t (ht : t ∈ L) => ones_le D Y hT b ht
  have k := key L hL (by rw [hs]; exact h)
  rw [hs] at k
  unfold least keysOf
  rw [List.map_map]
  refine k.trans (le_of_eq ?_)
  rw [List.sum_toFinset _ D.nodup]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have h1 := hL t ht
  rw [saving_eq D]; exact slot_get h1

theorem no_rings (A : Acyclic L) (hx : IsEmbedding 𝔾 y) (hT : ∀ t ∈ 𝕋, (𝔾).IsNClique 3 t) : OddCycles.oddRings 𝕋 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro R hR
  obtain ⟨⟨v0, h0⟩, f⟩ := ring_two (flat D) hR
  have sh : ∀ v ∈ R, v ∈ cen L := fun v hv => (shared_iff D).1 (f v hv).1
  obtain ⟨v, hv, B, hB, vB, h⟩ := A ((cen L).filter fun v => decide (v ∈ R)) (List.mem_sublists.2 List.filter_sublist) (List.ne_nil_of_mem (List.mem_filter.2 ⟨sh v0 h0, by simpa using h0⟩))
  have vR : v ∈ R := by simpa using (List.mem_filter.1 hv).2
  obtain ⟨w, wB, wv, wR⟩ := (f v vR).2 B (by simpa using hB) vB
  exact wv (h w (List.mem_filter.2 ⟨sh w wR, by simpa using wR⟩) wB)

theorem s2_eq (f : ℕ → ℕ → ℕ) (g : Fin 29 → ℕ) : s2 f (codesOf L) ((cen L).map g) = ((cen L).map fun v => f (code L v) (g v)).sum := by
  unfold s2 codesOf; rw [List.zipWith_map, List.zipWith_self]

theorem capped_eq : BlockedCandidates.capped 𝔾 𝕋 = s2 rcap (codesOf L) ((cen L).map (mm 𝔾)) := by
  rw [s2_eq D Y, ← sum_shared D]
  unfold BlockedCandidates.capped
  rw [← Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv := (Finset.mem_filter.1 hv).2
  obtain ⟨⟨s, t, st, th, cs, ct⟩, hba⟩ := type D v ((shared_iff D).1 hv)
  have hc := D.codes v ((shared_iff D).1 hv)
  have h2 : (∃ r ∈ through 𝕋 v, ReflectedRepairs.cm 𝕋 r v = 2) ↔ code L v / 10 = 2 := by
    rw [th]; simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, cs, ct]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    omega
  simp only [h2, rcap, ex_eq D Y]

/-- **(1) and (2) of 056r** in the form of the check. -/
theorem two_holds (A : Acyclic L) (hp : ∀ v, ¬IsShared 𝔾 v → 1 ≤ mm 𝔾 v) (hl : ∀ v ∈ cen L, lo (code L v) ≤ mm 𝔾 v) :
    two (least false (keysOf L)) (least true (keysOf L)) ((cen L).map (mm 𝔾)).sum (s2 uprice (codesOf L) ((cen L).map (mm 𝔾))) (s2 rcap (codesOf L) ((cen L).map (mm 𝔾)))
      ((codesOf L).map zc).sum (∑ v with ¬IsShared 𝔾 v, mm 𝔾 v) (surplus 𝔾 𝕋) = true := by
  have hx := Y.ks.embedding
  have hT : ∀ t ∈ 𝕋, (𝔾).IsNClique 3 t := fun t ht => EndPrices.mem_bases.1 (by rw [Y.eq]; exact ht)
  have hG : GraphUncolourable 𝔾 𝕋 := by
    have := Y.ks.uncol; rw [← Y.eq]; exact this
  obtain ⟨-, n2, n3⟩ := numbers D Y hp
  have ty : ∀ v, Shared 𝕋 v → ReflectedRepairs.OfType 𝕋 v (code L v / 10) (code L v % 10) ∧ code L v % 10 ≤ code L v / 10 := fun v hv => type D v ((shared_iff D).1 hv)
  have p1 : ∀ v ∈ priv 𝕋, 1 ≤ ex 𝔾 𝕋 v := fun v hv => by rw [ex_eq D Y]; exact hp v ((mem_priv' D Y).1 hv)
  have p2 : ∀ v, Shared 𝕋 v → code L v / 10 + code L v % 10 ≤ 1 → 1 ≤ ex 𝔾 𝕋 v := fun v hv h => by
    rw [ex_eq D Y]
    have h1 := (shared_iff D).1 hv
    have h2 := hl v h1
    have h3 := D.codes v h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with e | e | e | e | e <;> rw [e] at h h2 <;> simp [lo] at h2 h <;> omega
  have i1 := SavingsProof.first_inequality y 𝔾 𝕋 hx hT (flat D) hG (fun v => code L v / 10) (fun v => code L v % 10) ty p1 p2
  have i2 := TwentyFiveExtra.second_inequality y 𝔾 𝕋 hx hT (flat D) hG (fun v => code L v / 10) (fun v => code L v % 10) ty p1 p2
  have s1 := savings D Y hT false n3
  have s2' := savings D Y hT true n3
  have e1 : ∑ v with Shared 𝕋 v, BlockedCandidates.price (code L v / 10) (code L v % 10) (ex 𝔾 𝕋 v) = s2 uprice (codesOf L) ((cen L).map (mm 𝔾)) := by
    rw [s2_eq D Y, sum_shared D]; congr 1; exact List.map_congr_left fun v _ => by rw [ex_eq D Y]; rfl
  have e2 : ∑ v ∈ priv 𝕋, ex 𝔾 𝕋 v = ∑ v with ¬IsShared 𝔾 v, mm 𝔾 v := by rw [sum_priv D Y]; exact Finset.sum_congr rfl fun v _ => ex_eq D Y v
  have e3 : ∑ v with Shared 𝕋 v, (446582 * ex 𝔾 𝕋 v + 122963 * (code L v / 10 + code L v % 10)) =
      446582 * ((cen L).map (mm 𝔾)).sum + 122963 * ((codesOf L).map zc).sum := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_shared D, sum_shared D]
    unfold codesOf; rw [List.map_map]
    congr 2
    · congr 1; exact List.map_congr_left fun v _ => ex_eq D Y v
  rw [e1, e2] at i1
  rw [e1, e2, e3, capped_eq D Y, no_rings D Y A hx hT, Finset.card_empty] at i2
  have eD : 44 + surplus 𝔾 𝕋 - ∑ v with ¬IsShared 𝔾 v, mm 𝔾 v = pOne 𝔾 𝕋 := by omega
  unfold two
  rw [eD, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
  constructor <;> omega

end

end LineFifty
