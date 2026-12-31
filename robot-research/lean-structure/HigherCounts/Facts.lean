import HigherCounts.Combine
import HigherCounts.Part
import SixUntouched.Main

/-!
# What the cited results give on a line (066h, section 1): the lower bounds for `m`, `k ≤ 4` and `k ≤ 5`, `E ≥ 24`; and the change to the numbering
-/

open Classical TriangleRules

namespace HigherCounts

open NoFourfold (Covered Shared through)
open ReflectedRepairs (ex OfType)
open EndPrices (IsShared zz mm qq kk partners bases mem_bases)
open ThreeLoose (numExtra)

/-! ### The load -/

theorem load_eq {V : Type} [Fintype V] {x : V → E} (S : Flat12 x) (H : SixUntouched.LoadBound) (h30 : Fintype.card V ≤ 30) (v : V) :
    EndPrices.numBases (orthGraph x) v + kk (orthGraph x) v ≤ 6 := by
  have h1 := H x S.ks h30 v
  have h2 := SixUntouched.free_card_eq S.rays v
  have h3 := EndPrices.touched_flat S.flat S.sq v
  have h4 : (EndPrices.touched (orthGraph x) v).card + (TwoThreefold.free (orthGraph x) v).card = (bases (orthGraph x)).card := by
    unfold EndPrices.touched TwoThreefold.free
    rw [← Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) (fun t => ∃ u ∈ t, (orthGraph x).Adj v u)]
    congr 1
    refine congrArg Finset.card ?_
    ext t; simp only [Finset.mem_filter]; push Not; exact Iff.rfl
  have h5 := S.twelve
  have h6 : (TwoThreefold.bases (orthGraph x)).card = (bases (orthGraph x)).card := rfl
  omega

/-! ### Other centres in a base -/

theorem cm_card {V : Type} {T : Finset (Finset V)} {t : Finset V} {v : V} (h : v ∈ FlatBudget.sharedIn T t) : ReflectedRepairs.cm T t v + 1 = (FlatBudget.sharedIn T t).card :=
  Finset.card_erase_add_one h

theorem cm_zero {V : Type} {T : Finset (Finset V)} {t : Finset V} {v u : V} (h : ReflectedRepairs.cm T t v = 0) (hu : u ∈ FlatBudget.sharedIn T t) : u = v := by
  by_contra uv
  exact Finset.card_ne_zero_of_mem (Finset.mem_erase.2 ⟨uv, hu⟩) h

theorem two_through {V : Type} [Fintype V] {T : Finset (Finset V)} {r t : Finset V} {u : V} (hn : r ≠ t) (hr : r ∈ T) (ht : t ∈ T) (ur : u ∈ r) (ut : u ∈ t) : Shared T u := by
  refine FlatBudget.shared_iff.2 ?_
  rw [← Finset.card_pair hn]
  refine Finset.card_le_card fun s hs => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  exacts [FlatBudget.mem_through.2 ⟨hr, ur⟩, FlatBudget.mem_through.2 ⟨ht, ut⟩]

/-! ### On a line -/

section
variable {L : Bases} {y : Fin 29 → E} (D : Good L) (Y : Sys L y)

local notation "𝔾" => orthGraph y
local notation "𝕋" => List.toFinset L

include D Y

theorem not_partner {v u : Fin 29} {t : Finset (Fin 29)} (ht : t ∈ L) (hv : v ∈ t) (hu : u ∈ t) : ¬Partner 𝔾 v u := fun h =>
  (EndPrices.partner_iff.1 h).2 ⟨t, by rw [Y.eq]; simpa using ht, hv, hu⟩

theorem mates_eq {v : Fin 29} (hv : v ∈ cen L) : zz 𝔾 v = code L v / 10 + code L v % 10 := by
  rw [← D.mates v hv]
  unfold zz zl
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 29).filter _)]
  congr 1; ext u
  simp only [EndPrices.mates, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter, List.mem_finRange, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true, isShared D Y]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1.1.symm, h3⟩, ?_⟩
    by_contra hn
    refine h2 (EndPrices.partner_iff.2 ⟨h1, ?_⟩)
    rintro ⟨t, ht, a, b⟩
    rw [Y.eq] at ht
    exact hn ⟨t, by simpa using ht, a, b⟩
  · rintro ⟨⟨h1, h2⟩, t, ht, a, b⟩
    have hb : t ∈ bases 𝔾 := by rw [Y.eq]; simpa using ht
    exact ⟨⟨(mem_bases.1 hb).1 (Finset.mem_coe.2 a) (Finset.mem_coe.2 b) (Ne.symm h1), not_partner D Y ht a b⟩, h2⟩

theorem tri_iff {v : Fin 29} (hv : v ∈ cen L) : code L v / 10 = 2 ↔ ManyMates.Tri y v := by
  have h := D.triple v hv
  rw [← decide_eq_true_iff (p := code L v / 10 = 2), ← h]
  unfold triL ManyMates.Tri
  rw [List.any_eq_true, Y.eq]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, mem_thr, List.mem_toFinset,
    isShared D Y]
  exact ⟨fun ⟨t, ⟨a, b⟩, c⟩ => ⟨t, a, b, fun u hu => (c u).resolve_left (not_not.2 hu)⟩, fun ⟨t, a, b, c⟩ => ⟨t, ⟨a, b⟩, fun u => or_iff_not_imp_left.2 fun h => c u (not_not.1 h)⟩⟩

/-- A base of a centre without other centres. -/
theorem lonely {v u : Fin 29} {t : Finset (Fin 29)} (h : ReflectedRepairs.cm 𝕋 t v = 0) (hu : u ∈ t) (uv : u ≠ v) : ∀ r ∈ bases 𝔾, u ∈ r → t ∈ bases 𝔾 → r = t := by
  intro r hr ur ht
  rw [Y.eq] at hr ht
  by_contra hn
  exact uv (cm_zero h (Finset.mem_filter.2 ⟨hu, two_through hn hr ht ur hu⟩))

theorem codes (C : Cited) (h20 : ∀ v ∈ cen L, code L v = 20 → 1 ≤ mm 𝔾 v) : Codes y (code L) := by
  have S := flat12 D Y
  have hT : ∀ t ∈ 𝕋, (𝔾).IsNClique 3 t := fun t ht => mem_bases.1 (by rw [Y.eq]; exact ht)
  have hG : GraphUncolourable 𝔾 𝕋 := by have := Y.ks.uncol; rw [← Y.eq]; exact this
  have hc : ReflectedRepairs.RayCritical 𝔾 𝕋 := by have := critical C.twelve S (by simp); rwa [Y.eq] at this
  refine ⟨fun v hv => D.codes v ((isShared D Y).1 hv), fun v hv => mates_eq D Y ((isShared D Y).1 hv), fun v hv => tri_iff D Y ((isShared D Y).1 hv), fun v hv => ?_, fun v hv => ?_⟩
  · have hv := (isShared D Y).1 hv
    have ty := type D v hv
    have h1 := D.codes v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h | h | h | h
    · obtain ⟨⟨s, t, st, th, c1, c2⟩, -⟩ := ty
      rw [h] at c1 c2
      have ms : s ∈ through 𝕋 v := by rw [th]; simp
      have mt : t ∈ through 𝕋 v := by rw [th]; simp
      obtain ⟨sT, vs⟩ := FlatBudget.mem_through.1 ms
      obtain ⟨tT, vt⟩ := FlatBudget.mem_through.1 mt
      rw [← Y.eq] at sT tT
      rw [h]
      refine two_extra C.forcing S (by simp) sT tT st vs vt (fun u hu uv r hr ur => ?_) fun r hr vr => ?_
      · rcases (show u ∈ s ∨ u ∈ t by simpa using hu) with h | h
        exacts [Or.inl (lonely D Y c1 h uv r hr ur sT), Or.inr (lonely D Y c2 h uv r hr ur tT)]
      · rw [Y.eq] at hr
        have : r ∈ through 𝕋 v := FlatBudget.mem_through.2 ⟨hr, vr⟩
        rw [th] at this; simpa using this
    · rw [h, ← ex_eq D Y]
      exact BlockedCandidates.active_le hT hG hc ty.1 ty.2 (by rw [h])
    · rw [h]; exact Nat.zero_le _
    · rw [h]; exact h20 v hv h
  · have h1 := load_eq S C.load (by simp) v
    have h2 := (isShared D Y).1 hv
    rw [numBases_eq' D Y, mem_cen.1 h2] at h1; omega

theorem privates (C : Cited) (v : Fin 29) (hv : ¬IsShared 𝔾 v) : 1 ≤ mm 𝔾 v ∧ kk 𝔾 v ≤ 5 := by
  have S := flat12 D Y
  have hG : GraphUncolourable 𝔾 𝕋 := by have := Y.ks.uncol; rw [← Y.eq]; exact this
  have hc : ReflectedRepairs.RayCritical 𝔾 𝕋 := by have := critical C.twelve S (by simp); rwa [Y.eq] at this
  have h1 := D.one_two v (List.mem_finRange v)
  have h2 : (thr L v).length = 1 := h1.resolve_right fun h => hv ((isShared D Y).2 (mem_cen.2 h))
  refine ⟨?_, ?_⟩
  · rw [← ex_eq D Y]; exact ReflectedRepairs.private_pos hG hc (by rw [card_through D, h2])
  · have h1 := load_eq S C.load (by simp) v
    rw [numBases_eq' D Y, h2] at h1; omega

/-- **`E ≥ 24`** (046b, a theorem of `SinksCandidates`). -/
theorem least24 (C : Cited) : 24 ≤ numExtra 𝔾 := by
  have S := flat12 D Y
  have hT : ∀ t ∈ 𝕋, (𝔾).IsNClique 3 t := fun t ht => mem_bases.1 (by rw [Y.eq]; exact ht)
  have hG : GraphUncolourable 𝔾 𝕋 := by have := Y.ks.uncol; rw [← Y.eq]; exact this
  have hc : ReflectedRepairs.RayCritical 𝔾 𝕋 := by have := critical C.twelve S (by simp); rwa [Y.eq] at this
  have h := (SinksCandidates.the_table_critical y 𝔾 𝕋 Y.ks.embedding hT (flat D) hG hc).1
  have e : ∀ s : Finset (Fin 29), (∀ v, v ∈ s) → s.card = 29 := fun s hs => by rw [Finset.eq_univ_iff_forall.2 hs]; simp
  have h2 := h (e _ fun v => by obtain ⟨t, ht, hv⟩ := covered D Y v; simp only [Finset.mem_biUnion, id]; exact ⟨t, ht, hv⟩) (by rw [List.toFinset_card_of_nodup D.nodup, D.length])
  have e1 : numExtra 𝔾 = FlatBudget.numExtra 𝔾 𝕋 := by
    unfold numExtra FlatBudget.numExtra
    refine SimpleGraph.Iso.card_edgeFinset_eq ⟨Equiv.refl _, fun {v u} => ?_⟩
    change (FlatBudget.extraGraph 𝔾 𝕋).Adj v u ↔ Partner 𝔾 v u
    symm
    rw [EndPrices.partner_iff, Y.eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun t ht a b => h2 ⟨t, ht, a, b⟩⟩, covered D Y v, covered D Y u⟩
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, fun ⟨t, ht, a, b⟩ => h2 t ht a b⟩
  rw [e1]; exact h2

/-- **A centre of code 20 without extra neighbours**: its base of three centres is redundant. -/
theorem twenty {v : Fin 29} (hv : v ∈ cen L) (h : code L v = 20) (h0 : mm 𝔾 v = 0) :
    ∃ B ∈ L, (∀ u ∈ B, u ∈ cen L) ∧ GraphUncolourable 𝔾 ((bases 𝔾).erase B) := by
  have S := flat12 D Y
  obtain ⟨⟨s, t, st, th, c1, c2⟩, -⟩ := type D v hv
  rw [h] at c1 c2
  have ms : s ∈ through 𝕋 v := by rw [th]; simp
  have mt : t ∈ through 𝕋 v := by rw [th]; simp
  obtain ⟨sT, vs⟩ := FlatBudget.mem_through.1 ms
  obtain ⟨tT, vt⟩ := FlatBudget.mem_through.1 mt
  have sL : s ∈ L := by simpa using sT
  rw [← Y.eq] at sT tT
  refine ⟨s, sL, fun u hu => ?_, by convert redundant S sT tT st vs vt (fun r hr vr => by
    rw [Y.eq] at hr
    have : r ∈ through 𝕋 v := FlatBudget.mem_through.2 ⟨hr, vr⟩
    rw [th] at this; simpa using this) (fun u hu uv r hr ur => lonely D Y c2 hu uv r hr ur tT) h0⟩
  · by_cases uv : u = v
    · rwa [uv]
    · have h3 := (mem_bases.1 sT).card_eq
      have e : FlatBudget.sharedIn 𝕋 s = s := by
        refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
        have h4 : v ∈ FlatBudget.sharedIn 𝕋 s := Finset.mem_filter.2 ⟨vs, (shared_iff D).2 hv⟩
        have h5 := cm_card h4
        omega
      rw [← e] at hu
      exact (shared_iff D).1 (Finset.mem_filter.1 hu).2

end

/-! ### The numbering -/

/-- The extra pairs under a renaming. -/
def extraIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) : ThreeLoose.extraGraph G ≃g ThreeLoose.extraGraph H where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    change Partner H (φ a) (φ b) ↔ Partner G a b
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨φ.map_adj_iff.1 h1, fun ⟨z, a1, a2⟩ => h2 ⟨φ z, φ.map_adj_iff.2 a1, φ.map_adj_iff.2 a2⟩⟩
    · rintro ⟨h1, h2⟩
      refine ⟨φ.map_adj_iff.2 h1, fun ⟨z, a1, a2⟩ => h2 ⟨φ.symm z, ?_, ?_⟩⟩
      · rw [← φ.map_adj_iff, φ.apply_symm_apply]; exact a1
      · rw [← φ.map_adj_iff, φ.apply_symm_apply]; exact a2

/-- **It is enough to treat the rays `0, …, 28`.** -/
theorem atLeast_of {i n : ℕ} (D : Good (line i)) (h : ∀ y : Fin 29 → E, Sys (line i) y → n ≤ numExtra (orthGraph y)) : AtLeast i n := by
  intro V _ x hx hV ⟨e, he⟩
  have hb : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, by simp [hV]⟩
  let ε := Equiv.ofBijective e hb
  let y : Fin 29 → E := fun i => x (e i)
  let φ : orthGraph y ≃g orthGraph x := ⟨ε, by
    intro a b
    exact ⟨fun h => ⟨fun h' => h.1 (by rw [h']), h.2⟩, fun h => ⟨fun h' => h.1 (e.injective h'), h.2⟩⟩⟩
  have ks : IsKS y := by
    refine ⟨fun v => hx.ne_zero _, fun v w h => hx.not_parallel _ _ fun h' => h (e.injective h'), fun c hc => ?_⟩
    obtain ⟨u, v, w, h1, h2, h3, h4⟩ := hx.uncolourable (e '' c) (by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
      exact hc v hv w hw fun h' => h (by rw [h']))
    obtain ⟨u, rfl⟩ := hb.2 u; obtain ⟨v, rfl⟩ := hb.2 v; obtain ⟨w, rfl⟩ := hb.2 w
    exact ⟨u, v, w, fun h => h1 (by rw [h]), fun h => h2 (by rw [h]), fun h => h3 (by rw [h]), h4.1, h4.2.1, h4.2.2.1, fun h => h4.2.2.2.1 ⟨u, h, rfl⟩, fun h => h4.2.2.2.2.1 ⟨v, h, rfl⟩,
      fun h => h4.2.2.2.2.2 ⟨w, h, rfl⟩⟩
  have eq : bases (orthGraph y) = (line i).toFinset := by
    ext t
    have h1 : t ∈ bases (orthGraph y) ↔ t.map e ∈ bases (orthGraph x) := by
      rw [mem_bases, mem_bases, SimpleGraph.isNClique_iff, SimpleGraph.isNClique_iff, Finset.card_map]
      refine and_congr_left fun _ => ⟨fun h => ?_, fun h a ha b hb hab => ?_⟩
      · rintro _ ha _ hb hab
        obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
        obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
        exact φ.map_adj_iff.2 (h ha' hb' fun h' => hab (by rw [h']))
      · have h' : (orthGraph x).Adj (e a) (e b) := h (Finset.mem_coe.2 (Finset.mem_map_of_mem e ha)) (Finset.mem_coe.2 (Finset.mem_map_of_mem e hb)) fun h' => hab (e.injective h')
        exact φ.map_adj_iff.1 h'
    rw [h1]
    have h2 : t.map e ∈ bases (orthGraph x) ↔ t.map e ∈ (line i).toFinset.map (Finset.mapEmbedding e).toEmbedding := by
      have : bases (orthGraph x) = (line i).toFinset.map (Finset.mapEmbedding e).toEmbedding := he
      rw [this]
    rw [h2]
    exact Finset.mem_map' (Finset.mapEmbedding e).toEmbedding
  have h1 := h y ⟨ks, eq⟩
  have e1 : numExtra (orthGraph y) = numExtra (orthGraph x) := by unfold numExtra; exact (extraIso φ).card_edgeFinset_eq
  have e2 := edges (flat12 D ⟨ks, eq⟩)
  have e3 : (orthGraph y).edgeFinset.card = (orthGraph x).edgeFinset.card := φ.card_edgeFinset_eq
  omega

end HigherCounts
