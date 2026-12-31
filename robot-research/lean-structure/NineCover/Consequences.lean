import NineCover.Main
import FiveUntouched.Main

/-!
# Section 3 of 056bm: consequences

All from `ExternalNine` (hypothesis `H`; `external_nine` proves it from the searches).

* `external_list`: the theorem for a list of nine bases among more rays.
* `ten_forced_one`: ten bases that force `u` to one: `n ≥ 24`, and at equality `u` occurs at least twice.
* `two_arrows`: arrows into different private slots of one base, twelve bases.
* `multiplicity`, `thirteen`, `fourteen`, `fifteen`: a ray in all bases but nine.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open Exchange
open TypeCosts (Colours)
open CubicArrows (cover PrivateSlot)
open SeparatedTargets (Source Listed listed_of mult)
open ForcedCosts (Geometric Never LooseBase)
open NineTransfer (ExternalNine)

set_option linter.unusedSectionVars false

namespace NineCover

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {u v w z a b c : V} {A B C : Finset V} {X : E}

/-- **The theorem for a list**: nine bases `F` that are all the bases on their rays; there may be other rays and bases elsewhere. -/
theorem external_list (H : ExternalNine) (hG : Geometric x F) (h9 : F.card = 9) (h0 : X ≠ 0)
    (hb : ∀ c, Colours (orthGraph x) F c → ∃ a ∈ c, ⟪X, x a⟫_ℝ = 0) : 22 ≤ (cover F).ncard := by
  have cb : Cutting.bases (fun v : cover F => x v) = TwoThreefold.bases (orthGraph fun v : cover F => x v) := cut_bases
  rw [← ForcedCosts.sub_card]
  refine H (fun v : cover F => x v) X (ForcedCosts.sub_rays hG) (by rw [← cb, ForcedCosts.card_sub hG, h9]) (fun v => by rw [← cb]; exact ForcedCosts.sub_covered hG v) h0
    fun c c1 c2 => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ⟨a', h1, rfl⟩, h2⟩ := hb _ (ForcedCosts.sub_colours hG (c := c) ⟨c2, by rw [cb]; exact hcon⟩)
  exact c1 a' h1 h2

/-- The same for a ray `z` among the rays: it need not be in the nine bases. -/
theorem never_list (H : ExternalNine) (hG : Geometric x F) (h9 : F.card = 9) (hz : Never x F z) : 22 ≤ (cover F).ncard :=
  external_list H hG h9 (hG.rays.ne_zero z) fun c hc => by
    by_contra hno
    push Not at hno
    refine hz (insert z c) ⟨?_, fun t ht => ?_⟩ (Or.inl rfl)
    · rintro a (rfl | ha) b (rfl | hb) h
      exacts [h.ne rfl, hno b hb h.2, hno a ha h.symm.2, hc.indep a ha b hb h]
    · obtain ⟨a, h1, h2⟩ := hc.meets t ht
      exact ⟨a, h1, Or.inr h2⟩

/-! ### Ten bases that force a one -/

/-- **"Ten bases forcing one."**  `F`: ten bases, all the bases on their rays; every colouring gives 1 to `u`.  For every base `{u, a, b}` of the ten: `a` and `b` are in
no other base, and the nine others cover at least 22 rays.  Hence at least 24 rays, and with exactly 24 the ray `u` is in at least two of the bases. -/
theorem ten_forced_one (H : ExternalNine) (hG : Geometric x F) (h10 : F.card = 10) (h1 : ∀ c, Colours (orthGraph x) F c → u ∈ c) :
    (∀ t ∈ F, u ∈ t → (∀ a ∈ t, a ≠ u → ∀ s ∈ F, a ∈ s → s = t) ∧ 22 ≤ (cover (F.erase t)).ncard) ∧
      24 ≤ (cover F).ncard ∧ ((cover F).ncard = 24 → 2 ≤ mult F u) := by
  have priv : ∀ t ∈ F, u ∈ t → ∀ a ∈ t, a ≠ u → ∀ s ∈ F, a ∈ s → s = t := by
    intro t ht hu a ha n s hs has
    have adj := (hG.base t ht).isClique hu ha n.symm
    have k := ForcedCosts.never_mult hG.rays hG.base (F := F) (u := a) fun c hc hac => hc.indep u (h1 c hc) a hac adj
    exact Finset.card_le_one.1 (by unfold mult at k; omega : (F.filter fun t => a ∈ t).card ≤ 1) s (Finset.mem_filter.2 ⟨hs, has⟩) t (Finset.mem_filter.2 ⟨ht, ha⟩)
  have nine : ∀ t ∈ F, u ∈ t → 22 ≤ (cover (F.erase t)).ncard := by
    intro t ht hu
    obtain ⟨a, ha, n⟩ := Finset.exists_mem_ne (by rw [(hG.base t ht).card_eq]; norm_num : 1 < t.card) u
    have adj := (hG.base t ht).isClique hu ha n.symm
    have na : a ∉ cover (F.erase t) := fun ⟨s, hs, k⟩ => (Finset.mem_erase.1 hs).1 (priv t ht hu a ha n s (Finset.mem_erase.1 hs).2 k)
    refine never_list H (z := a) ⟨hG.rays, fun s hs => hG.base s (Finset.mem_erase.1 hs).2, fun s hs k => Finset.mem_erase.2 ⟨fun e => na (k a (e ▸ ha)), hG.full s hs fun b hb => ?_⟩⟩
      (by rw [Finset.card_erase_of_mem ht, h10]) fun c hc hac => ?_
    · obtain ⟨r, hr, h⟩ := k b hb; exact ⟨r, (Finset.mem_erase.1 hr).2, h⟩
    · refine hc.indep u (h1 c ⟨hc.indep, fun s hs => ?_⟩) a hac adj
      by_cases e : s = t
      · exact ⟨a, e ▸ ha, hac⟩
      · exact hc.meets s (Finset.mem_erase.2 ⟨e, hs⟩)
  obtain ⟨t, ht, hu⟩ := (TypeCosts.one_ten hG.rays hG.base ⟨SeparatedTargets.exists_colouring hG.rays hG.base h10.le, h1⟩).1
  obtain ⟨p, q, up, uq, pq, hm⟩ := TypeCosts.triple_at (hG.base t ht) hu
  have out : ∀ a ∈ t, a ≠ u → a ∉ cover (F.erase t) := fun a ha n ⟨s, hs, k⟩ => (Finset.mem_erase.1 hs).1 (priv t ht hu a ha n s (Finset.mem_erase.1 hs).2 k)
  have pt := (hm p).2 (by simp)
  have qt := (hm q).2 (by simp)
  have np := out p pt up.symm
  have nq := out q qt uq.symm
  have sub : ∀ {R : Set V}, R ⊆ cover F → Disjoint (cover (F.erase t)) R → (cover (F.erase t)).ncard + R.ncard ≤ (cover F).ncard := fun {R} h1 h2 => by
    rw [← Set.ncard_union_eq h2 ForcedCosts.cover_finite (ForcedCosts.cover_finite.subset h1)]
    refine Set.ncard_le_ncard (Set.union_subset ?_ h1) ForcedCosts.cover_finite
    rintro v ⟨s, hs, k⟩; exact ⟨s, (Finset.mem_erase.1 hs).2, k⟩
  have k9 := nine t ht hu
  refine ⟨fun t ht hu => ⟨priv t ht hu, nine t ht hu⟩, ?_, fun h24 => ?_⟩
  · have := sub (R := {p, q}) (by rintro _ (rfl | rfl); exacts [⟨t, ht, pt⟩, ⟨t, ht, qt⟩]) (by
      rw [Set.disjoint_right]; rintro _ (rfl | rfl); exacts [np, nq])
    rw [Set.ncard_pair pq] at this; omega
  · by_contra hlt
    have nu : u ∉ cover (F.erase t) := fun ⟨s, hs, k⟩ => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hs
      have : 1 < mult F u := Finset.one_lt_card.2 ⟨s, Finset.mem_filter.2 ⟨h2, k⟩, t, Finset.mem_filter.2 ⟨ht, hu⟩, h1⟩
      omega
    have := sub (R := {u, p, q}) (by rintro _ (rfl | rfl | rfl); exacts [⟨t, ht, hu⟩, ⟨t, ht, pt⟩, ⟨t, ht, qt⟩]) (by
      rw [Set.disjoint_right]; rintro _ (rfl | rfl | rfl); exacts [nu, np, nq])
    rw [Set.ncard_insert_of_notMem (by simp [up, uq]), Set.ncard_pair pq] at this; omega

/-! ### Arrows into the same base -/

section finite
variable [Fintype V]

/-- **"Arrows into the same basis"**, twelve bases, any number of rays.  Arrows from two different bases `A`, `C` to different private rays of `B`: `B` is loose and disjoint
from `A` and `C`, and the nine other bases cover at least 22 rays (056bl: 21).  Every set `Z` of rays of `A`, `B`, `C` that are in none of the nine others adds to it. -/
theorem two_arrows (H : ExternalNine) (h : IsKS x) (hT : (Cutting.bases x).card = 12) (s : Source x (Cutting.bases x) A a v) (s' : Source x (Cutting.bases x) C c w)
    (hAC : A ≠ C) (hB : B ∈ Cutting.bases x) (hv : PrivateSlot (Cutting.bases x) B v) (hw : PrivateSlot (Cutting.bases x) B w) (hvw : v ≠ w) :
    LooseBase (Cutting.bases x) B ∧ Disjoint A B ∧ Disjoint C B ∧ 22 ≤ (cover (Cutting.bases x \ {A, B, C})).ncard ∧
      25 + (A.filter fun r => ∀ t ∈ Cutting.bases x, r ∈ t → t = A).card + (C.filter fun r => ∀ t ∈ Cutting.bases x, r ∈ t → t = C).card ≤ Fintype.card V := by
  have hL := listed_of h
  have hAB : A ≠ B := fun e => s.out (e ▸ hv.1)
  have hCB : C ≠ B := fun e => s'.out (e ▸ hw.1)
  obtain ⟨p, q, hp, hq, hpq, hm⟩ := TypeCosts.triple_at (hL.base B hB) hv.1
  obtain ⟨z, hz, zv, zw, hB3⟩ : ∃ z ∈ B, z ≠ v ∧ z ≠ w ∧ ∀ r ∈ B, r = v ∨ r = w ∨ r = z := by
    rcases (hm w).1 hw.1 with rfl | rfl | rfl
    · exact absurd rfl hvw
    · exact ⟨q, (hm q).2 (by simp), hq.symm, hpq.symm, fun r => (hm r).1⟩
    · exact ⟨p, (hm p).2 (by simp), hp.symm, hpq, fun r hr => by rcases (hm r).1 hr with k | k | k <;> simp [k]⟩
  obtain ⟨-, -, k1, k2⟩ := ForcedCosts.two_into hL s s' hAC hv hw hvw hB hz zv zw
  have oz : ∀ t ∈ Cutting.bases x, z ∈ t → t = B := fun t ht k =>
    Finset.card_le_one.1 (by unfold mult at k1; omega : ((Cutting.bases x).filter fun t => z ∈ t).card ≤ 1) t (Finset.mem_filter.2 ⟨ht, k⟩) B (Finset.mem_filter.2 ⟨hB, hz⟩)
  have hBl : LooseBase (Cutting.bases x) B := ⟨hB, fun r hr => by
    rcases hB3 r hr with rfl | rfl | rfl
    exacts [hv.2, hw.2, oz]⟩
  have d1 := ForcedCosts.arrow_disjoint hL s hv hB
  have d2 := ForcedCosts.arrow_disjoint hL s' hw hB
  have gone : ∀ D, (D = A ∨ D = B ∨ D = C) → ∀ r, (∀ t ∈ Cutting.bases x, r ∈ t → t = D) → r ∉ cover (Cutting.bases x \ {A, B, C}) := by
    rintro D hD r hr ⟨t, ht, k⟩
    rw [Finset.mem_sdiff] at ht
    exact ht.2 (by rw [hr t ht.1 k]; simpa using hD)
  have hc : (Cutting.bases x \ {A, B, C}).card = 9 := by
    have := CubicArrows.card_rest (P := {A, B, C}) (F := Cutting.bases x) (by simp [Finset.insert_subset_iff, s.base, s'.base, hB])
    rw [Finset.card_eq_three.2 ⟨A, B, C, hAB, hAC, hCB.symm, rfl⟩] at this
    omega
  have k22 := never_list H (F := Cutting.bases x \ {A, B, C}) (z := z) ⟨hL.rays, CubicArrows.base_rest hL, fun t ht k => Finset.mem_sdiff.2 ⟨Cutting.mem_bases.2 ht, fun hD => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    exacts [gone t (by simp) a s.only (k a s.mem), gone t (by simp) z oz (k z hz), gone t (by simp) c s'.only (k c s'.mem)]⟩⟩ hc k2
  refine ⟨hBl, d1, d2, k22, ?_⟩
  have l := ForcedCosts.lost (x := x) (P := {A, B, C}) ((A.filter fun r => ∀ t ∈ Cutting.bases x, r ∈ t → t = A) ∪ (C.filter fun r => ∀ t ∈ Cutting.bases x, r ∈ t → t = C) ∪ B)
    fun r hr => by
      simp only [Finset.mem_union, Finset.mem_filter] at hr
      rcases hr with (hr | hr) | hr
      exacts [gone A (by simp) r hr.2, gone C (by simp) r hr.2, gone B (by simp) r (hBl.2 r hr)]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, (hL.base B hB).card_eq] at l
  · omega
  · refine Finset.disjoint_left.2 fun r h1 h2 => ?_
    exact hAC ((Finset.mem_filter.1 h2).2 A s.base (Finset.mem_filter.1 h1).1)
  · refine Finset.disjoint_union_left.2 ⟨d1.mono_left (Finset.filter_subset _ _), d2.mono_left (Finset.filter_subset _ _)⟩

/-- **"Two loose bases cannot point to distinct private slots of a common basis"**, `T = 12`, `n ≤ 30`. -/
theorem no_two_loose_arrows (H : ExternalNine) (h : IsKS x) (hT : (Cutting.bases x).card = 12) (hn : Fintype.card V ≤ 30) (s : Source x (Cutting.bases x) A a v)
    (s' : Source x (Cutting.bases x) C c w) (hAC : A ≠ C) (hB : B ∈ Cutting.bases x) (hv : PrivateSlot (Cutting.bases x) B v) (hw : PrivateSlot (Cutting.bases x) B w)
    (hvw : v ≠ w) : ¬(LooseBase (Cutting.bases x) A ∧ LooseBase (Cutting.bases x) C) := by
  rintro ⟨hA, hC⟩
  have k := (two_arrows H h hT s s' hAC hB hv hw hvw).2.2.2.2
  rw [Finset.filter_true_of_mem hA.2, Finset.filter_true_of_mem hC.2, (Cutting.mem_bases.1 hA.1).card_eq, (Cutting.mem_bases.1 hC.1).card_eq] at k
  omega

/-- **"At `n = 29` the same exclusion holds if one source basis is loose and the other has just one shared slot"**: at least two private rays are enough. -/
theorem no_loose_and_one_shared (H : ExternalNine) (h : IsKS x) (hT : (Cutting.bases x).card = 12) (hn : Fintype.card V ≤ 29) (s : Source x (Cutting.bases x) A a v)
    (s' : Source x (Cutting.bases x) C c w) (hAC : A ≠ C) (hB : B ∈ Cutting.bases x) (hv : PrivateSlot (Cutting.bases x) B v) (hw : PrivateSlot (Cutting.bases x) B w)
    (hvw : v ≠ w) (hA : LooseBase (Cutting.bases x) A) : (C.filter fun r => ∀ t ∈ Cutting.bases x, r ∈ t → t = C).card ≤ 1 := by
  have k := (two_arrows H h hT s s' hAC hB hv hw hvw).2.2.2.2
  rw [Finset.filter_true_of_mem hA.2, (Cutting.mem_bases.1 hA.1).card_eq] at k
  omega

/-! ### Large multiplicity -/

local notation "𝔾" => orthGraph x

/-- The bases that miss `v`. -/
noncomputable def missing (x : V → E) (v : V) : Finset (Finset V) := (Cutting.bases x).filter fun t => v ∉ t

theorem not_cover_missing : v ∉ cover (missing x v) := fun ⟨_, ht, h⟩ => (Finset.mem_filter.1 ht).2 h

theorem missing_card {r : ℕ} (hT : (Cutting.bases x).card = TwoThreefold.mul 𝔾 v + r) : (missing x v).card = r := by
  have := Finset.card_filter_add_card_filter_not (s := Cutting.bases x) fun t => v ∈ t
  have e : ((Cutting.bases x).filter fun t => v ∈ t).card = TwoThreefold.mul 𝔾 v := by rw [cut_bases]; rfl
  unfold missing
  omega

/-- "The nine bases missing `v` ... forbid selecting `v`", so they cover at least 22 rays. -/
theorem missing_22 (H : ExternalNine) (h : IsKS x) (hT : (Cutting.bases x).card = TwoThreefold.mul 𝔾 v + 9) : 22 ≤ (cover (missing x v)).ncard := by
  have hL := listed_of h
  refine never_list H (z := v) ⟨hL.rays, fun t ht => hL.base t (Finset.mem_filter.1 ht).1, fun t ht k => Finset.mem_filter.2 ⟨Cutting.mem_bases.2 ht, fun hv =>
    not_cover_missing (k v hv)⟩⟩ (missing_card hT) fun c hc hvc => hL.none c ⟨hc.indep, fun t ht => ?_⟩
  by_cases hv : v ∈ t
  · exact ⟨v, hv, hvc⟩
  · exact hc.meets t (Finset.mem_filter.2 ⟨ht, hv⟩)

/-- The mates of `v`: two for each base. -/
theorem mates_count (h : IsKS x) : (Finset.univ.filter fun y => CommonMate.Mate 𝔾 v y).card = 2 * TwoThreefold.mul 𝔾 v := by
  have hL := listed_of h
  have e : (Finset.univ.filter fun y => CommonMate.Mate 𝔾 v y) = ((TwoThreefold.bases 𝔾).filter fun t => v ∈ t).biUnion fun t => t.erase v := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_erase]
    exact ⟨fun ⟨h, t, ht, a, b⟩ => ⟨t, ⟨ht, a⟩, h.ne', b⟩, fun ⟨t, ⟨ht, a⟩, n, b⟩ => ⟨adj_in ht a b n.symm, t, ht, a, b⟩⟩
  rw [e, Finset.card_biUnion, Finset.sum_congr rfl fun t ht => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
  · rfl
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.1 ht).2, (mem_bases'.1 (Finset.mem_filter.1 ht).1).card_eq]
  · intro t ht t' ht' n
    rw [Function.onFun, Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
    obtain ⟨t3, t4⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht')
    exact n (TwoThreefold.base_eq (SevenApart.noSquare hL.rays) t1 t3 (Finset.mem_erase.1 h1).1 (Finset.mem_erase.1 h1).2 t2 (Finset.mem_erase.1 h2).2 t4)

/-- "The nine bases missing `v` cover exactly `n - 1 - 2 r + h` rays": at most, and exactly if every ray is in a base.  Any number of bases. -/
theorem cover_missing (h : IsKS x) : (cover (missing x v)).ncard + 1 + 2 * TwoThreefold.mul 𝔾 v ≤ Fintype.card V + (sharedMates x v).card ∧
    ((∀ w, ∃ t ∈ Cutting.bases x, w ∈ t) → (cover (missing x v)).ncard + 1 + 2 * TwoThreefold.mul 𝔾 v = Fintype.card V + (sharedMates x v).card) := by
  set M := Finset.univ.filter fun y => CommonMate.Mate 𝔾 v y with hM
  set R := ForcedCosts.rayset (missing x v) with hR
  have cR : (cover (missing x v)).ncard = R.card := by rw [← Set.ncard_coe_finset]; congr 1; ext w; exact ForcedCosts.mem_rayset.symm
  have hv : v ∉ R := fun h => not_cover_missing (ForcedCosts.mem_rayset.1 h)
  have hv' : v ∉ M := fun h => (Finset.mem_filter.1 h).2.1.ne rfl
  -- the shared mates are the mates in the nine bases
  have cap : M ∩ R = sharedMates x v := by
    ext w
    rw [Finset.mem_inter, hR, ForcedCosts.mem_rayset, hM]
    unfold sharedMates
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun ⟨k, t, ht, t1, t2⟩ => ⟨fun ⟨s, hs, k'⟩ => ?_, fun k2 => ?_⟩
    · obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
      rw [cut_bases] at s1
      exact Finset.one_lt_card.2 ⟨s, Finset.mem_filter.2 ⟨s1, k'⟩, t, Finset.mem_filter.2 ⟨ht, t2⟩, fun e => s2 (e ▸ t1)⟩
    · obtain ⟨s, hs, n⟩ := Finset.exists_mem_ne k2 t
      obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
      refine ⟨s, Finset.mem_filter.2 ⟨by rw [cut_bases]; exact s1, fun hvs => n ?_⟩, s2⟩
      exact TwoThreefold.base_eq (SevenApart.noSquare (listed_of h).rays) s1 ht k.ne hvs s2 t1 t2
  have u := Finset.card_union_add_card_inter M R
  rw [cap, mates_count h] at u
  have c1 : (insert v (M ∪ R)).card = (M ∪ R).card + 1 := Finset.card_insert_of_notMem fun h => (Finset.mem_union.1 h).elim hv' hv
  refine ⟨?_, fun hc => ?_⟩
  · have := Finset.card_le_univ (insert v (M ∪ R)); omega
  · have : insert v (M ∪ R) = Finset.univ := Finset.eq_univ_of_forall fun w => by
      by_cases e : w = v
      · simp [e]
      obtain ⟨t, ht, k⟩ := hc w
      refine Finset.mem_insert_of_mem (Finset.mem_union.2 ?_)
      by_cases hvt : v ∈ t
      · rw [cut_bases] at ht
        exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, adj_in ht hvt k (Ne.symm e), t, ht, hvt, k⟩)
      · exact Or.inr (ForcedCosts.mem_rayset.2 ⟨t, Finset.mem_filter.2 ⟨ht, hvt⟩, k⟩)
    rw [this, Finset.card_univ] at c1
    omega

/-- The bases of `FiveUntouched` are the same. -/
theorem base_same {t : Finset V} : t ∈ FiveUntouched.bases x ↔ t ∈ Cutting.bases x := by
  rw [Cutting.mem_bases]; exact SimpleGraph.mem_cliqueFinset_iff

/-- "The `h` shared mates require different bases among the other four": they are at most the bases that miss `v` and are touched by it.  Any number of bases. -/
theorem shared_le_touched (h : IsKS x) : (sharedMates x v).card + (FiveUntouched.untouched x v).card ≤ (missing x v).card := by
  have hL := listed_of h
  have ex : ∀ w ∈ sharedMates x v, ∃ s ∈ missing x v, w ∈ s := fun w hw => by
    obtain ⟨⟨k, t, ht, t1, t2⟩, k2⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨s, hs, n⟩ := Finset.exists_mem_ne k2 t
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
    exact ⟨s, Finset.mem_filter.2 ⟨by rw [cut_bases]; exact s1, fun hvs => n
      (TwoThreefold.base_eq (SevenApart.noSquare hL.rays) s1 ht k.ne hvs s2 t1 t2)⟩, s2⟩
  choose! f f1 f2 using ex
  have adj : ∀ w ∈ sharedMates x v, (𝔾).Adj v w := fun w hw => (Finset.mem_filter.1 hw).2.1.1
  have i : ((sharedMates x v).image f).card = (sharedMates x v).card := Finset.card_image_of_injOn fun p hp q hq e =>
    NineRequired.separate hL.rays (hL.base _ (Finset.mem_filter.1 (f1 p hp)).1) (Finset.mem_filter.1 (f1 p hp)).2 (f2 p hp) (by rw [e]; exact f2 q hq) (adj p hp).2 (adj q hq).2
  rw [← i, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card (Finset.union_subset (fun t ht => ?_) fun t ht => ?_)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ht; exact f1 w hw
    · unfold FiveUntouched.untouched at ht
      obtain ⟨t0, t2⟩ := Finset.mem_filter.1 ht
      have t1 : t ∈ Cutting.bases x := base_same.1 t0
      refine Finset.mem_filter.2 ⟨t1, fun hv => ?_⟩
      obtain ⟨a, ha, n⟩ := Finset.exists_mem_ne (by rw [(hL.base t t1).card_eq]; norm_num : 1 < t.card) v
      exact t2 a ha ((hL.base t t1).isClique hv ha n.symm).2
  · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h1
    unfold FiveUntouched.untouched at h2
    exact (Finset.mem_filter.1 h2).2 w (f2 w hw) (adj w hw).2

/-- **"Large multiplicity"**: `v` in all bases but nine, `r = T - 9`.  `23 + 2 r - n ≤ h` for every number of rays, and `h ≤ 4` for `n ≤ 30`.  Not needed: ray-critical. -/
theorem multiplicity (H : ExternalNine) (h : IsKS x) (hT : (Cutting.bases x).card = TwoThreefold.mul 𝔾 v + 9) :
    23 + 2 * TwoThreefold.mul 𝔾 v ≤ Fintype.card V + (sharedMates x v).card ∧ (Fintype.card V ≤ 30 → (sharedMates x v).card ≤ 4) := by
  have k1 := missing_22 H h hT
  have k2 := (cover_missing (v := v) h).1
  have k3 := shared_le_touched (v := v) h
  rw [missing_card hT] at k3
  exact ⟨by omega, fun hn => by have := FiveUntouched.fiveUntouched30 x h hn v; omega⟩

/-- "At `T = 13` a fourfold ray needs at least two shared mates on 29 rays and at least one on 30." -/
theorem thirteen (H : ExternalNine) (h : IsKS x) (hT : (Cutting.bases x).card = 13) (h4 : TwoThreefold.mul 𝔾 v = 4) :
    (Fintype.card V ≤ 29 → 2 ≤ (sharedMates x v).card) ∧ (Fintype.card V ≤ 30 → 1 ≤ (sharedMates x v).card) := by
  have := (multiplicity H h (v := v) (by omega)).1
  exact ⟨fun _ => by omega, fun _ => by omega⟩

/-- "At `T = 14` a fivefold ray needs at least four and three, respectively." -/
theorem fourteen (H : ExternalNine) (h : IsKS x) (hT : (Cutting.bases x).card = 14) (h5 : TwoThreefold.mul 𝔾 v = 5) :
    (Fintype.card V ≤ 29 → (sharedMates x v).card = 4) ∧ (Fintype.card V ≤ 30 → 3 ≤ (sharedMates x v).card) := by
  have k := multiplicity H h (v := v) (by omega)
  exact ⟨fun hn => by have := k.2 (by omega); omega, fun _ => by omega⟩

/-- "For `T ≥ 15` no ray can have multiplicity `T - 9`", at most 30 rays. -/
theorem fifteen (H : ExternalNine) (h : IsKS x) (hn : Fintype.card V ≤ 30) (hT : 15 ≤ (Cutting.bases x).card) : TwoThreefold.mul 𝔾 v + 9 ≠ (Cutting.bases x).card := by
  intro e
  have k := multiplicity H h (v := v) e.symm
  have := k.2 hn
  omega

/-! ### Plugged into 056ar -/

/-- **056ar with 056bm proved**: the hypothesis `ExternalNine` of `NineTransfer.at_most_three` is replaced by the searches. -/
theorem transfer (S : NineTransfer.Nine x v) (H : NineTransfer.Searches) (H' : Searches) (hb : (NineTransfer.contexts 𝔾 v).card ≤ 3) :
    (NineTransfer.twofold 𝔾 v).card ≤ 3 ∧ 24 ≤ (NineTransfer.activeRays 𝔾 v).card + (NineTransfer.contexts 𝔾 v).card :=
  NineTransfer.at_most_three S H (external_nine H') hb

end finite
end NineCover
