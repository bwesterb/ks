import GenerationFifteen.Statement
import FlatThirteen.Main

/-!
# Generation from one missed base through fifteen bases (math-model 107zzf): proofs

READ THIS.  `generates` (the theorem), `many_generating` (16 - T different misses through fifteen bases); `select`, `selectable_in`, `inside_le`: section 1.
-/

open TriangleRules OneCut OneFailure UnreachedComponent TwoExceptions GeneratingClasses
open scoped InnerProductSpace
open SevenPairs (reached subset_reached)

namespace GenerationFifteen
variable {V : Type} [Fintype V] {x : V → E} {S : Set V} {F : Fin 3 → V}

/-- **One chosen ray can be selected** in `R ∪ F` if at most ten bases there miss it. -/
theorem select (N : NinetyOne) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F)
    (h10 : 10 ≤ (outside x S).ncard) {s : V} (hs : s ∈ S) (ten : ∀ L : Finset (Finset V), L ⊆ inside x (reached x S ∪ Set.range F) → (∀ t ∈ L, s ∉ t) → L.card ≤ 10) :
    ∃ c, ColoursOn (orthGraph x) (outside x S)ᶜ c ∧ s ∈ c ∧ ∃ i, blk x S (F i) ∉ c := by
  classical
  have sp := split (x := x) (S := S)
  have sc := side_card h o
  set Y := reached x S ∪ Set.range F with hYdef
  have hY : s ∈ Y := Or.inl (subset_reached hs)
  have hF : ∀ i, F i ∈ Y := fun i => Or.inr ⟨i, rfl⟩
  have hc : ∃ c, ColoursOn (orthGraph x) Y c ∧ s ∈ c := by
    by_contra hno
    have adj : ∀ a b : Y, (orthGraph fun v : Y => x v).Adj a b ↔ (orthGraph x).Adj a b := fun a b =>
      ⟨fun k => ⟨fun e => k.1 (Subtype.ext e), k.2⟩, fun k => ⟨fun e => k.1 (congrArg Subtype.val e), k.2⟩⟩
    have lft : ∀ c, ColoursOn (orthGraph fun v : Y => x v) Set.univ c → ColoursOn (orthGraph x) Y (Subtype.val '' c) := by
      intro c hc
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨v, -, rfl⟩; exact v.2
      · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ a
        exact hc.indep v hv w hw ((adj _ _).2 a)
      · intro a ha b hb d hd t
        rcases hc.meets ⟨a, ha⟩ trivial ⟨b, hb⟩ trivial ⟨d, hd⟩ trivial ⟨(adj _ _).2 t.1, (adj _ _).2 t.2.1, (adj _ _).2 t.2.2⟩ with k | k | k
        exacts [Or.inl ⟨_, k, rfl⟩, Or.inr (Or.inl ⟨_, k, rfl⟩), Or.inr (Or.inr ⟨_, k, rfl⟩)]
    obtain ⟨e, -, he⟩ := N Y (fun v => x v) ⟨s, hY⟩ ⟨fun _ => hx.ks.ne_zero _, fun _ _ n => hx.ks.not_parallel _ _ fun e => n (Subtype.ext e)⟩
      (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega) (fun L hL => by
        classical
        have key := ten (L.image fun t => t.map (Function.Embedding.subtype _)) (fun t ht => ?_) fun t ht => ?_
        · rwa [Finset.card_image_of_injective _ fun _ _ e => Finset.map_injective _ e] at key
        · obtain ⟨t, h1, rfl⟩ := Finset.mem_image.1 ht
          obtain ⟨a, b, d, ⟨k1, k2, k3⟩, rfl⟩ := base_iff.1 (hL t h1).1
          refine mem_inside.2 ⟨base_iff.2 ⟨a, b, d, ⟨(adj _ _).1 k1, (adj _ _).1 k2, (adj _ _).1 k3⟩, by simp [Finset.map_insert]⟩, fun v hv => ?_⟩
          obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hv
          exact w.2
        · obtain ⟨t, h1, rfl⟩ := Finset.mem_image.1 ht
          intro hv
          obtain ⟨w, hw, e⟩ := Finset.mem_map.1 hv
          exact (hL t h1).2 (by rw [← show w = ⟨s, hY⟩ from Subtype.ext e]; exact hw)) fun c hc hm => hno ⟨Subtype.val '' c, lft c hc, ⟨_, hm, rfl⟩⟩
    · -- the base `F` has three rays of degree three, and 091 has no such base
      have dF : ∀ i, (Finset.univ.filter fun j => adj091 (e.symm ⟨F i, hF i⟩) j = true).card ≤ 3 := by
        intro i
        have sub : (Finset.univ.filter fun j => adj091 (e.symm ⟨F i, hF i⟩) j = true).image (fun j => (e j : V)) ⊆ insert (blk x S (F i)) ((Finset.univ.erase i).image F) := by
          intro w hw
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
          have a := (he _ _).2 (Finset.mem_filter.1 hj).2
          rw [e.apply_symm_apply] at a
          have a := (adj _ _).1 a
          rcases (e j).2 with k | ⟨l, k⟩
          · exact Finset.mem_insert.2 (Or.inl (nbr o (o.axes i) k a))
          · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨l, Finset.mem_erase.2 ⟨fun q => a.ne ?_, Finset.mem_univ _⟩, k⟩)
            show F i = _
            rw [← k, q]
        have c1 := Finset.card_le_card sub
        rw [Finset.card_image_of_injective _ fun a b q => e.injective (Subtype.ext q)] at c1
        have c2 := Finset.card_insert_le (blk x S (F i)) ((Finset.univ.erase i).image F)
        have c3 := Finset.card_image_le (s := Finset.univ.erase i) (f := F)
        have c4 : (Finset.univ.erase i).card = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; rfl
        omega
      have aF : ∀ i j, i ≠ j → adj091 (e.symm ⟨F i, hF i⟩) (e.symm ⟨F j, hF j⟩) = true := fun i j n => by
        rw [← he, e.apply_symm_apply, e.apply_symm_apply, adj]; exact h.base i j n
      have := deg091 _ _ _ (aF 0 1 (by decide)) (aF 0 2 (by decide)) (aF 1 2 (by decide))
      have := dF 0; have := dF 1; have := dF 2
      omega
  obtain ⟨c, hc, hsc⟩ := hc
  have e : (outside x S)ᶜ = reached x S := by rw [outside, compl_compl]
  refine ⟨c ∩ reached x S, e.symm ▸ hc.mono Set.subset_union_left, ⟨hsc, subset_reached hs⟩, ?_⟩
  have key : ∀ i, F i ∈ c → ∃ i, blk x S (F i) ∉ c ∩ reached x S := fun i hi => ⟨i, fun k => hc.indep _ hi _ k.1 (blk_spec o (o.axes i)).2⟩
  rcases hc.meets _ (hF 0) _ (hF 1) _ (hF 2) ⟨h.base 0 1 (by decide), h.base 0 2 (by decide), h.base 1 2 (by decide)⟩ with k | k | k
  exacts [key _ k, key _ k, key _ k]


/-- The bases in `R ∪ F` are those in `R` and `F`. -/
theorem inside_le (hx : RayCritical x) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F) : (inside x (reached x S ∪ Set.range F)).card ≤ (within (orthGraph x) (outside x S)).ncard + 1 := by
  classical
  have sub : (inside x (reached x S ∪ Set.range F) : Set (Finset V)) ⊆ insert (Finset.univ.image F) (within (orthGraph x) (outside x S)) := by
    intro t ht
    obtain ⟨b, y⟩ := mem_inside.1 (Finset.mem_coe.1 ht)
    by_cases k : ∃ i, F i ∈ t
    · obtain ⟨i, hi⟩ := k
      refine Or.inl ?_
      have bb := b
      obtain ⟨p, q, r, ⟨k1, k2, k3⟩, e⟩ := base_iff.1 b
      have c3 : t.card = 3 := by rw [e]; exact Finset.card_eq_three.2 ⟨p, q, r, k1.ne, k2.ne, k3.ne, rfl⟩
      have cl : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → (orthGraph x).Adj v w := by
        rw [e]; intro v hv w hw n
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
        rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> first | exact absurd rfl n | assumption | exact SimpleGraph.Adj.symm (by assumption)
      -- the blocker of `F i` is the only neighbour in `R`
      have no : blk x S (F i) ∉ t := fun m => by
        have bR := blk_in o (o.axes i)
        have oF : ∀ j, F j ∉ reached x S := fun j k => o.axes j k
        obtain ⟨w, hw⟩ : ((t.erase (F i)).erase (blk x S (F i))).Nonempty := Finset.card_pos.1 (by
          have nq : blk x S (F i) ≠ F i := fun q => oF i (by rw [← q]; exact bR)
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨nq, m⟩), Finset.card_erase_of_mem hi, c3]; omega)
        obtain ⟨w1, hw⟩ := Finset.mem_erase.1 hw; obtain ⟨w2, w3⟩ := Finset.mem_erase.1 hw
        rcases y w w3 with wR | ⟨j, rfl⟩
        · exact w1 (nbr o (o.axes i) wR (cl _ hi _ w3 w2.symm))
        · obtain ⟨l, li, lj⟩ : ∃ l : Fin 3, l ≠ i ∧ l ≠ j := (by decide : ∀ i j : Fin 3, ∃ l : Fin 3, l ≠ i ∧ l ≠ j) i j
          have ij : i ≠ j := fun q => w2 (by rw [q])
          exact FlatThirteen.sq hx.ks (fun q : blk x S (F i) = F l => oF l (q ▸ bR)) (fun q => w2 q.symm) (cl _ m _ hi fun q => oF i (q ▸ bR)) (cl _ m _ w3 (Ne.symm w1)) (h.base l i li) (h.base l j lj)
      refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · rcases y w hw with wR | ⟨j, rfl⟩
        · by_cases q : F i = w
          · rw [← q]; exact Finset.mem_image_of_mem F (Finset.mem_univ i)
          · exact absurd (nbr o (o.axes i) wR (cl _ hi _ hw q) ▸ hw) no
        · exact Finset.mem_image_of_mem F (Finset.mem_univ j)
      · rw [c3]; exact Finset.card_image_le.trans (by simp)
    · push Not at k
      refine Or.inr ⟨b, fun v hv => ?_⟩
      rcases y v hv with r | ⟨i, rfl⟩
      · exact fun q => q r
      · exact absurd hv (k i)
  have := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at this
  exact this.trans (Set.ncard_insert_le _ _)

/-- **Section 1**: at fifteen bases every ray of `S` in a base of `R` can be selected; all of them, if `R` has at most nine bases. -/
theorem selectable_in (N : NinetyOne) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) (hT : (Cutting.bases x).card = 15) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F)
    (h10 : 10 ≤ (outside x S).ncard) : SelectableIn (orthGraph x) S (outside x S) F (blk x S) := fun s hs ⟨t, ⟨t1, t2⟩, st⟩ => by
  classical
  refine select N hx hn h o h10 hs fun L sub no => ?_
  have e := side_eight hx h o
  have m : t ∈ inside x (reached x S ∪ Set.range F) := mem_inside.2 ⟨t1, fun v hv => Or.inl (not_not.1 (t2 v hv))⟩
  have := Finset.card_le_card (fun r hr => Finset.mem_erase.2 ⟨fun q => no r hr (q ▸ st), sub hr⟩ : L ⊆ (inside x (reached x S ∪ Set.range F)).erase t)
  rw [Finset.card_erase_of_mem m] at this
  omega

theorem selectable_all (N : NinetyOne) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F)
    (h10 : 10 ≤ (outside x S).ncard) (ten : (inside x (reached x S ∪ Set.range F)).card ≤ 10) : Selectable (orthGraph x) S (outside x S) F (blk x S) := fun _ hs =>
  select N hx hn h o h10 hs fun _ sub _ => (Finset.card_le_card sub).trans ten

/-- **The theorem of 107zzf**: through fifteen bases. -/
theorem generates (H : Cited) (R : Runs) (H' : Cited15) (R' : Runs15) : Theorem107zzf := fun V _ x S F hx hn hT h => by
  by_cases k : (Cutting.bases x).card ≤ 14
  · exact GeneratingClasses.generates H R hx hn k h
  have h15 : (Cutting.bases x).card = 15 := by omega
  rcases H.toGeneration.obstacle hx hn h with e | o
  · exact Or.inl (Set.compl_empty_iff.1 e)
  rcases through_nine H.wings hx hn h o with e | h10
  · exact Or.inr (justF hx h o e)
  exfalso
  have U := unsigned hx h o
  have tT : (triangles (orthGraph x)).ncard = 15 := by rw [triangles_card]; exact h15
  have O' : Outside15 (orthGraph x) S (outside x S) F (mu x S) (blk x S) := ⟨U, by rw [Nat.card_eq_fintype_card]; exact hn, tT, signs_free hx.ks h.base, H.sixForOne V x S F hx.ks h,
    H'.four V x hx hn h15, H'.present V x hx hn h15, H'.absent V x hx hn h15⟩
  have e := side_eight hx h o
  have r1 := R'.eleven V _ S _ F _ _ O' (selectable_in H.ninetyOne hx hn h15 h o h10) fun k => selectable_all H.ninetyOne hx hn h o h10 ((inside_le hx h o).trans (by omega))
  have h12 : 12 ≤ (outside x S).ncard := by omega
  have sel := selectable_all H.ninetyOne hx hn h o h10 (by omega)
  have r2 := R'.twelve V _ S _ F _ _ O' sel
  have r3 := R'.fourteen V _ S _ F _ _ O' sel
  have r4 := R'.large V _ S _ F _ _ O' sel
  omega

section many
open Classical Finset
open TwoThreefold (bases mul mem_bases)
open FifteenOff (Indep)
open GeneratingMinimum (no_ks)
open TwoInteriors (TwelveBases)
open ManyMisses

/-- **The consequence** with 107zze: through fifteen bases, `16 - T` different bases are the only miss of a generating selection. -/
theorem many_generating (O : Theorem107zzf) (Z : ForcedOne.OneNeeds 25) (T12 : TwelveBases) (P : PairsAtFifteen) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30) (T15 : #(bases (orthGraph x)) ≤ 15) :
    16 ≤ #(bases (orthGraph x)) + #{t ∈ bases (orthGraph x) | GeneratingMiss x t} := by
  refine (many_misses Z T12 P rc.ks n30 (by omega)).trans (Nat.add_le_add_left (card_le_card fun t ht => ?_) _)
  obtain ⟨tB, ⟨-, S, ind, hit⟩, nex⟩ := mem_filter.1 ht
  refine mem_filter.2 ⟨tB, S, ind, ?_⟩
  have miss : ∀ v ∈ t, v ∉ S := fun v vt vS => no_ks rc.ks (c := S) (fun a ha b hb => not_adj ind ha hb) fun s hs => by
    by_cases e : s = t
    · exact ⟨v, e ▸ vt, vS⟩
    · exact hit s hs e
  refine ⟨miss, hit, ?_⟩
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.1 (mem_bases.1 tB).2
  have d := (mem_bases.1 tB).1
  have f : OneFailure.IsOneFailure (orthGraph x) (S : Set V) ![a, b, c] := by
    refine ⟨fun i j ij => ?_, fun p hp q hq => not_adj ind hp hq, fun i => ?_, fun p q r h => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | (refine d _ ?_ _ ?_ ?_ <;> simp [ab, ac, bc, ab.symm, ac.symm, bc.symm])
    · fin_cases i
      exacts [miss a (by simp), miss b (by simp), miss c (by simp)]
    · have B := base_mk h.1 h.2.1 h.2.2
      by_cases e : ({p, q, r} : Finset V) = {a, b, c}
      · refine Or.inr (Or.inr (Or.inr fun i => ?_))
        have : (![a, b, c] : Fin 3 → V) i ∈ ({p, q, r} : Finset V) := by rw [e]; fin_cases i <;> simp
        simpa using this
      · obtain ⟨z, h1, h2⟩ := hit _ B e
        simp only [mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl
        exacts [Or.inl h2, Or.inr (Or.inl h2), Or.inr (Or.inr (Or.inl h2))]
  refine (O V x (S : Set V) _ rc n30 (by rw [cutting_bases]; exact T15) f).resolve_right fun k => ?_
  obtain ⟨-, one, three, -⟩ := k
  refine nex ⟨tB, fun z hz => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, (![a, b, c] : Fin 3 → V) i = z := by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  refine ⟨?_, ?_⟩
  · have h : mul (orthGraph x) ((![a, b, c] : Fin 3 → V) i) = OneFailure.mult (orthGraph x) ((![a, b, c] : Fin 3 → V) i) := by
      unfold OneFailure.mult mul SixResidual.times
      rw [← Set.ncard_coe_finset]
      exact congrArg Set.ncard (by ext t; simp [TwoThreefold.bases, SimpleGraph.mem_cliqueFinset_iff])
    rw [h]; exact one i
  · have h := three i
    rw [← h, ← Set.ncard_coe_finset]; exact congrArg Set.ncard (by ext w; simp)
end many
end GenerationFifteen
