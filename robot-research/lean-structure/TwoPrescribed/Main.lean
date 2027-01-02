import TwoPrescribed.Statement
import FlatThirteen.Main
import ManyMisses.Main

/-!
# Two prescribed rays and nine bases left (math-model 107zzc, 107zzd): proofs

READ THIS.  `any_order`, `one_covered`, `thirteen_up` (107zzc), `all` (107zzd); `count`, `count_single`: the rays needed by a failure.
-/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul Together load mem_bases)
open FourMarksNine ProjectChoice NineInPaths FourMarksRepair NineteenAvailable TwentyAvailable
open FewMarksThirty (times Repair)
open FlatThirteen (sq ad base_mk)

namespace TwoPrescribed
variable {V : Type} [Fintype V] {x : V → E} {u v : V}

theorem mem_Av {a : V} : a ∈ Av x u v ↔ ¬(orthGraph x).Adj u a ∧ ¬(orthGraph x).Adj v a ∧ 1 ≤ times (missed (orthGraph x) u v) a := by
  unfold Av; rw [mem_av]; exact ⟨fun h => ⟨fun k => h.1 (Or.inl k), fun k => h.1 (Or.inr k), h.2⟩, fun h => ⟨fun k => k.elim h.1 h.2.1, h.2.2⟩⟩

theorem av_ne {a : V} (h : a ∈ Av x u v) : a ≠ u ∧ a ≠ v := by
  obtain ⟨-, -, p⟩ := mem_Av.1 h
  obtain ⟨t, ht⟩ := card_pos.1 (show 0 < #{t ∈ missed (orthGraph x) u v | a ∈ t} from p)
  obtain ⟨tm, at'⟩ := mem_filter.1 ht
  exact ⟨fun e => (missed_mem.1 tm).2.1 (e ▸ at'), fun e => (missed_mem.1 tm).2.2 (e ▸ at')⟩

/-- **107zz and 107zzb**: a failure with its weights and degrees, and at least twenty available rays. -/
theorem failure (P : Placements) (Tw : Twelve) (H : EightBases) (F : FourMarks) (T : Threefold) (D : DegreeTwo) (ks : IsKS x) (c : Choice x u v) (ng : ¬Good x u v) : Failure x u v ∧ 20 ≤ #(Av x u v) := by
  have n20 : 20 ≤ #(Av x u v) := by
    by_contra h; exact ng (nineteen_available P Tw ks c.ne c.compatible c.nine c.five (by unfold Av Marks at h; omega))
  have hx : BowTies.IsRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  have nr : ¬Repair (orthGraph x) (missed (orthGraph x) u v) (Marks x u v) := fun r => ng (good_of_repair c.compatible c.nine (fun _ => Iff.rfl) r)
  obtain ⟨five, two, r2, tot⟩ := weights F T hx (missed_nine c.nine) c.five nr n20
  obtain ⟨-, -, dg⟩ := degree_three H F T D hx (missed_nine c.nine) c.five nr n20
  have same : ∀ a ∈ Av x u v, times (missed (orthGraph x) u v) a = mul (orthGraph x) a := fun a ha => by
    obtain ⟨h1, h2, -⟩ := mem_Av.1 ha
    exact same_times (av_ne ha).1 (av_ne ha).2 h1 h2
  have tw : ∀ a ∈ Av x u v, mul (orthGraph x) a = 1 ∨ mul (orthGraph x) a = 2 := fun a ha => by rw [← same a ha]; exact two a ha
  refine ⟨⟨ks, c, ng, five, tw, ?_, fun a ha => (dg a ha).1⟩, n20⟩
  have e : rep (missed (orthGraph x) u v) (Marks x u v) = {a ∈ Av x u v | mul (orthGraph x) a = 2} := by
    ext a; rw [mem_rep, mem_filter]
    constructor
    · intro h
      have m : a ∈ Av x u v := mem_av.2 ⟨h.1, by omega⟩
      have := tw a m; have := same a m; exact ⟨m, by omega⟩
    · intro h; exact ⟨(mem_av.1 h.1).1, by rw [same a h.1]; exact h.2.ge⟩
  rw [e] at tot; exact tot

/-- The mates of a ray: two in each of its bases, all different. -/
noncomputable def mates (x : V → E) (u : V) : Finset V := {t ∈ bases (orthGraph x) | u ∈ t}.biUnion fun t => t.erase u

theorem mates_card (ks : IsKS x) (u : V) : #(mates x u) = 2 * mul (orthGraph x) u := by
  unfold mates
  rw [card_biUnion fun t ht s hs n => disjoint_left.2 fun w a b => ?_, sum_congr rfl fun t ht => by
    obtain ⟨h1, h2⟩ := mem_filter.1 ht; rw [card_erase_of_mem h2, (mem_bases.1 h1).2]]
  · rw [sum_const, smul_eq_mul, mul_comm]; rfl
  · obtain ⟨t1, t2⟩ := mem_filter.1 ht; obtain ⟨s1, s2⟩ := mem_filter.1 hs
    obtain ⟨wu, wt⟩ := mem_erase.1 a; obtain ⟨-, ws⟩ := mem_erase.1 b
    exact n (ManyMisses.two_bases ks t1 s1 wu.symm t2 wt s2 ws)

theorem mates_adj {w : V} (h : w ∈ mates x u) : (orthGraph x).Adj u w := by
  obtain ⟨t, ht, a⟩ := mem_biUnion.1 h; obtain ⟨t1, t2⟩ := mem_filter.1 ht
  exact ad t1 t2 (mem_of_mem_erase a) (ne_of_mem_erase a).symm

/-- The bases split into those of `u`, those of `v` and the nine others. -/
theorem split (c : Choice x u v) : #(bases (orthGraph x)) = mul (orthGraph x) u + mul (orthGraph x) v + 9 := by
  have a := card_filter_add_card_filter_not (s := bases (orthGraph x)) fun t => u ∈ t
  have b := card_filter_add_card_filter_not (s := (bases (orthGraph x)).filter fun t => ¬u ∈ t) fun t => v ∈ t
  have e1 : ((bases (orthGraph x)).filter fun t => ¬u ∈ t).filter (fun t => ¬v ∈ t) = missed (orthGraph x) u v := by
    ext t; rw [missed_mem]; simp only [mem_filter]; tauto
  have e2 : ((bases (orthGraph x)).filter fun t => ¬u ∈ t).filter (fun t => v ∈ t) = {t ∈ bases (orthGraph x) | v ∈ t} := by
    ext t; simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun k => c.compatible (ad h.1 k h.2 c.ne)⟩, h.2⟩⟩
  rw [e1, e2, c.nine] at b
  have m1 : mul (orthGraph x) u = #{t ∈ bases (orthGraph x) | u ∈ t} := rfl
  have m2 : mul (orthGraph x) v = #{t ∈ bases (orthGraph x) | v ∈ t} := rfl
  omega

/-- Marked rays, available rays and the two choices are different. -/
theorem room (c : Choice x u v) (K : Finset V) (hK : ∀ w ∈ K, w ∈ Marks x u v) : #(Av x u v) + #K + 2 ≤ Fintype.card V := by
  have d1 : Disjoint (Av x u v) K := disjoint_left.2 fun a h k => (hK a k).elim (mem_Av.1 h).1 (mem_Av.1 h).2.1
  have d2 : Disjoint (Av x u v ∪ K) {u, v} := disjoint_left.2 fun a h k => by
    have k : a = u ∨ a = v := by simpa using k
    rcases mem_union.1 h with h | h'
    · rcases k with k | k; exacts [(av_ne h).1 k, (av_ne h).2 k]
    · clear h
      rcases k with rfl | rfl <;> rcases hK _ h' with h | h
      exacts [h.ne rfl, c.compatible h.symm, c.compatible h, h.ne rfl]
  rw [← card_pair c.ne, ← card_union_of_disjoint d1, ← card_union_of_disjoint d2]; exact card_le_univ _

theorem common_le (ks : IsKS x) (n : u ≠ v) : #{w | (orthGraph x).Adj u w ∧ (orthGraph x).Adj v w} ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  by_contra k
  obtain ⟨-, a1, a2⟩ := mem_filter.1 ha; obtain ⟨-, b1, b2⟩ := mem_filter.1 hb
  exact sq ks n k a1 b1 a2 b2

/-- **The count of section 1**: `N ≥ h + 2 + 2(T - 9) - 1`. -/
theorem count (ks : IsKS x) (c : Choice x u v) : #(Av x u v) + 2 * #(bases (orthGraph x)) ≤ Fintype.card V + 17 := by
  have r := room c (mates x u ∪ mates x v) fun w h => by
    rcases mem_union.1 h with h | h; exacts [Or.inl (mates_adj h), Or.inr (mates_adj h)]
  have i : #(mates x u ∩ mates x v) ≤ 1 := (card_le_card fun w h => by
    obtain ⟨a, b⟩ := mem_inter.1 h; exact mem_filter.2 ⟨mem_univ _, mates_adj a, mates_adj b⟩).trans (common_le ks c.ne)
  have e := card_union_add_card_inter (mates x u) (mates x v)
  rw [mates_card ks, mates_card ks] at e
  have := split c; omega

theorem Choice.symm (c : Choice x u v) : Choice x v u := by
  have e : missed (orthGraph x) v u = missed (orthGraph x) u v := by ext t; rw [missed_mem, missed_mem]; tauto
  have m : Marks x v u = Marks x u v := Set.ext fun w => Or.comm
  exact ⟨c.ne.symm, fun h => c.compatible h.symm, by rw [e]; exact c.nine, by rw [e, m]; exact c.five⟩

theorem good_symm (g : Good x v u) : Good x u v := by obtain ⟨I, a, b, h⟩ := g; exact ⟨I, b, a, h⟩

theorem all_but_one {A : Type} (B : Finset A) (Q : A → Prop) {i : DecidablePred Q} [j : DecidablePred fun t => ¬Q t] (h : #(@filter A (fun t => ¬Q t) j B) ≤ 1) : #B ≤ #(@filter A Q i B) + 1 := by
  have a := @card_filter_add_card_filter_not A B Q i j; omega

/-- **Prescribing `u` by 107zm**: if all neighbours of `v` are neighbours of `u`, the two can be extended. -/
theorem prescribe (ks : IsKS x) (c : Choice x u v) (v0 : mul (orthGraph x) v = 0) (sub : ∀ w, (orthGraph x).Adj v w → (orthGraph x).Adj u w) : Good x u v := by
  have on : ∀ t, ManyMisses.On x (x u) t ↔ u ∈ t := fun t => by
    constructor
    · rintro ⟨w, wt, k, e⟩
      by_contra h; exact ks.not_parallel w u (fun e => h (e ▸ wt)) k e
    · intro h; exact ⟨u, h, 1, by rw [one_smul]⟩
  have le : ∑ t ∈ bases (orthGraph x) with ¬ManyMisses.On x (x u) t, 1 ≤ 15 := by
    rw [← card_eq_sum_ones, filter_congr fun t _ => not_congr (on t)]
    have a := card_filter_add_card_filter_not (s := bases (orthGraph x)) fun t => u ∈ t
    have := split c
    have m1 : mul (orthGraph x) u = #{t ∈ bases (orthGraph x) | u ∈ t} := rfl
    omega
  obtain ⟨S, ind, perp, -, small⟩ := ManyMisses.protect ⟨ks.ne_zero, ks.not_parallel⟩ (ks.ne_zero u) (fun _ => 1) (fun _ => le_rfl) le
  have fu : ∀ w ∈ S, ¬(orthGraph x).Adj u w := fun w hw h => perp w hw h.2
  have fv : ∀ w ∈ S, ¬(orthGraph x).Adj v w := fun w hw h => fu w hw (sub w h)
  refine ⟨insert u (insert v (S : Set V)), Or.inl rfl, Or.inr (Or.inl rfl), ?_, ?_⟩
  · rintro p (rfl | rfl | hp) q (rfl | rfl | hq) r
    exacts [r.ne rfl, c.compatible r, fu q hq r, c.compatible r.symm, r.ne rfl, fv q hq r, fu p hp r.symm, fv p hp r.symm, ManyMisses.not_adj ind hp hq r]
  · refine all_but_one _ (fun t => ∃ a ∈ t, a ∈ insert u (insert v (S : Set V))) ((card_le_card fun t ht => ?_).trans (by rw [card_eq_sum_ones]; exact small))
    obtain ⟨tB, no⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨tB, fun h => no ⟨u, (on t).1 h, Or.inl rfl⟩, fun w wt wS => no ⟨w, wt, Or.inr (Or.inr wS)⟩⟩

/-- **The case of one covered choice**: `N ≤ h + 2T - 16` would leave no room. -/
theorem one_covered (ks : IsKS x) (c : Choice x u v) (v0 : mul (orthGraph x) v = 0) (small : Fintype.card V + 16 ≤ #(Av x u v) + 2 * #(bases (orthGraph x))) : Good x u v := by
  refine prescribe ks c v0 fun w h => ?_
  by_contra k
  have r := room c (insert w (mates x u)) fun z hz => by
    rcases mem_insert.1 hz with rfl | hz; exacts [Or.inr h, Or.inl (mates_adj hz)]
  rw [card_insert_of_notMem fun m => k (mates_adj m), mates_card ks] at r
  have := split c; omega

/-- **Criticality**: thirty rays and at most twelve bases, while every uncolourable family of at most 29 rays has at least thirteen. -/
theorem critical_of (H : LooseFull.ThirteenBases) (hx : IsKS x) (n30 : Fintype.card V ≤ 30) (t12 : #(bases (orthGraph x)) ≤ 12) : OneCut.RayCritical x := by
  refine ⟨hx, fun q => ?_⟩
  let y : {w // w ≠ q} → E := fun w => x w
  have hno : ¬IsKS y := by
    intro hy
    have h1 := H y hy (by have : Fintype.card {w // w ≠ q} = Fintype.card V - 1 := Set.card_ne_eq q; omega)
    have h2 : #(bases (orthGraph y)) ≤ #(bases (orthGraph x)) := by
      refine card_le_card_of_injOn (fun t => t.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_
      · intro t ht
        rw [mem_coe] at ht
        rw [mem_coe]
        refine SimpleGraph.mem_cliqueFinset_iff.2 ⟨?_, by rw [card_map, LooseFull.base_card ht]⟩
        · intro a ha b hb hab
          rw [mem_coe, mem_map] at ha hb
          obtain ⟨a', ha, rfl⟩ := ha
          obtain ⟨b', hb, rfl⟩ := hb
          exact ⟨hab, (LooseFull.base_adj ht ha hb fun e => hab (congrArg _ e)).2⟩
      · intro s _ t _ e; exact map_injective _ e
    omega
  have : ∃ c : Set {w // w ≠ q}, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → inner ℝ (y v) (y w) ≠ 0) ∧
      ¬∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ inner ℝ (y u) (y v) = 0 ∧ inner ℝ (y u) (y w) = 0 ∧ inner ℝ (y v) (y w) = 0 ∧ u ∉ c ∧ v ∉ c ∧ w ∉ c := by
    by_contra hc; push Not at hc
    refine hno ⟨fun v => hx.ne_zero v, fun v w hvw => hx.not_parallel v w fun e => hvw (Subtype.ext e), fun c h1 => ?_⟩
    obtain ⟨u, v, w, h⟩ := hc c h1
    exact ⟨u, v, w, h⟩
  obtain ⟨c, h1, h2⟩ := this
  refine ⟨Subtype.val '' c, ?_, ?_, ?_⟩
  · rintro ⟨w, -, e⟩; exact w.2 e
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hvw
    exact h1 v hv w hw (fun e => hvw.1 (congrArg _ e)) hvw.2
  · intro t ht hq
    by_contra hno
    push Not at hno
    obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := card_eq_three.1 (LooseFull.base_card (G := orthGraph x) ht)
    have ma : a ∈ ({a, b, d} : Finset V) := by simp
    have mb : b ∈ ({a, b, d} : Finset V) := by simp
    have md : d ∈ ({a, b, d} : Finset V) := by simp
    refine h2 ⟨⟨a, fun e => hq (e ▸ ma)⟩, ⟨b, fun e => hq (e ▸ mb)⟩, ⟨d, fun e => hq (e ▸ md)⟩,
      fun e => ab (congrArg Subtype.val e), fun e => ad (congrArg Subtype.val e),
      fun e => bd (congrArg Subtype.val e), (LooseFull.base_adj ht ma mb ab).2, (LooseFull.base_adj ht ma md ad).2,
      (LooseFull.base_adj ht mb md bd).2, fun m => hno a ma ⟨_, m, rfl⟩, fun m => hno b mb ⟨_, m, rfl⟩,
      fun m => hno d md ⟨_, m, rfl⟩⟩

section main
variable (P : Placements) (Tw : Twelve) (H : EightBases) (F : FourMarks) (T : Threefold) (D : DegreeTwo)
include P Tw H F T D

/-- **"More generally N ≤ 2T + 2 suffices at any order."** -/
theorem any_order (ks : IsKS x) (c : Choice x u v) (small : Fintype.card V ≤ 2 * #(bases (orthGraph x)) + 2) : Good x u v := by
  by_contra ng
  have h := (failure P Tw H F T D ks c ng).2; have := count ks c; omega

/-- **The theorem of 107zzc**: at least thirteen bases. -/
theorem thirteen_up (R : Run13) (ks : IsKS x) (n30 : Fintype.card V ≤ 30) (t13 : 13 ≤ #(bases (orthGraph x))) (c : Choice x u v) : Good x u v := by
  by_contra ng
  obtain ⟨f, h⟩ := failure P Tw H F T D ks c ng
  have n := count ks c; have s := split c
  have e : #(bases (orthGraph x)) = 13 := by omega
  have v0 : mul (orthGraph x) v ≠ 0 := fun v0 => ng (one_covered ks c v0 (by omega))
  have c' := c.symm
  have sw : Av x v u = Av x u v := by ext a; have := split c; rw [mem_Av, mem_Av, show missed (orthGraph x) v u = missed (orthGraph x) u v by ext t; rw [missed_mem, missed_mem]; tauto]; tauto
  have u0 : mul (orthGraph x) u ≠ 0 := fun u0 => ng (good_symm (one_covered ks c' u0 (by rw [sw]; omega)))
  exact R V x u v ⟨f, n30, e, by omega, by omega⟩

/-- **The theorem of 107zzd**: through thirty rays no condition on the number of bases. -/
theorem all (R : Run13) (R' : Run12) (T12 : TwoInteriors.TwelveBases) (T13 : LooseFull.ThirteenBases) (Te : DenseStarts.Ten056ay) (O : DenseStarts.Ordinary066k) (L : SixUntouched.LoadBound) (Q : PairLoad)
    (I : OrdinaryInteriors.One) (ks : IsKS x) (n30 : Fintype.card V ≤ 30) (c : Choice x u v) : Good x u v := by
  by_cases t13 : 13 ≤ #(bases (orthGraph x))
  · exact thirteen_up P Tw H F T D R ks n30 t13 c
  have t12 : #(bases (orthGraph x)) = 12 := by have := T12 V x ks n30; omega
  have n : Fintype.card V = 30 := by by_contra k; exact t13 (T13 x ks (by omega))
  -- removing a ray leaves a colouring, since 29 rays need thirteen bases
  have crit : OneCut.RayCritical x := critical_of T13 ks n30 (by omega)
  have cov : ∀ w, 1 ≤ mul (orthGraph x) w := fun w => by
    obtain ⟨p, q, h1, h2, h3⟩ := OneFailure.inBase_of_critical crit w
    exact card_pos.2 ⟨{w, p, q}, mem_filter.2 ⟨base_mk h1 h2 h3, by simp⟩⟩
  have tw : ∀ w, mul (orthGraph x) w = 1 ∨ mul (orthGraph x) w = 2 := fun w => by have := cov w; have := Te V x ks n30 w; omega
  have main : ∀ {u v : V}, Choice x u v → mul (orthGraph x) v = 1 → Good x u v := fun {u v} c v1 => by
    by_contra ng
    obtain ⟨f, h⟩ := failure P Tw H F T D ks c ng
    have s := split c
    have fs := f.total
    have all : ∀ w, w ≠ u → w ≠ v → w ∉ Marks x u v → w ∈ Av x u v := fun w wu wv m => mem_Av.2 ⟨fun k => m (Or.inl k), fun k => m (Or.inr k), by
      rw [same_times wu wv (fun k => m (Or.inl k)) fun k => m (Or.inr k)]; exact cov w⟩
    have nb : #{w | w ∈ Marks x u v} + #(Av x u v) = 28 := by
      have r := room c {w | w ∈ Marks x u v} fun w h => (mem_filter.1 h).2
      have : (univ : Finset V) ⊆ (Av x u v ∪ univ.filter fun w => w ∈ Marks x u v) ∪ {u, v} := fun w _ => by
        by_cases a : w = u; · simp [a]
        by_cases b : w = v; · simp [b]
        by_cases m : w ∈ Marks x u v
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, m⟩))
        · exact mem_union_left _ (mem_union_left _ (all w a b m))
      have := card_le_card this
      have := card_union_le (Av x u v ∪ univ.filter fun w => w ∈ Marks x u v) {u, v}
      have := card_union_le (Av x u v) (univ.filter fun w => w ∈ Marks x u v)
      rw [card_univ] at *; have := card_pair c.ne; omega
    have ex := LooseFull.private_extra crit v1
    obtain ⟨w, hw⟩ := card_pos.1 ex
    refine R' V x u v ⟨f, crit, n, t12, tw, ⟨by omega, v1⟩, ⟨h, by omega⟩, nb, common_le ks c.ne, ⟨w, (mem_filter.1 hw).2.1, (mem_filter.1 hw).2.2⟩, fun a b h k => ?_, Q V x ks n30 t12, fun a => ?_, fun t ht o => ?_⟩
    · by_contra no
      have ha := tw a; have hb := tw b
      exact k (O V x ks n30 t12 a b (by omega) (by omega) h)
    · have := L x ks n30 a; omega
    · obtain ⟨z, hz⟩ := card_pos.1 (I x ⟨ks, n30, t12, fun w => by have := tw w; omega⟩ t ht o)
      exact ⟨z, (mem_filter.1 hz).2⟩
  have s := split c; have := cov u; have := tw v; have := tw u
  rcases (by omega : mul (orthGraph x) v = 1 ∨ mul (orthGraph x) u = 1) with h | h
  · exact main c h
  · exact good_symm (main c.symm h)
end main
end TwoPrescribed
