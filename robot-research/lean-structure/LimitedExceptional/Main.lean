import PrescribedRay.Main

/-!
# At most three exceptional bases: the hand parts and the consequence for prescribed rays (math-model 107zzl)
-/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open FifteenOff (Indep)
open OneCut (RayCritical)
open SevenPairs (reached)
open GeneratingMinimum (Exc rg mem_rg no_ks)
open ManyMisses
open PrescribedRay (Generated missed)
open OneCut OneFailure UnreachedComponent TwoExceptions GeneratingClasses

namespace LimitedExceptional
variable {V : Type} [Fintype V] {x : V → E} {v : V}

/-- **107zzk**: 107zzf without a bound on the number of bases. An independent selection that meets all bases but `F` generates, or `F` consists of private rays of degree three (`JustF`). -/
def Theorem107zzk : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (S : Set V) (F : Fin 3 → V), RayCritical x → Fintype.card V ≤ 30 → OneFailure.IsOneFailure (orthGraph x) S F →
  reached x S = Set.univ ∨ JustF x S F

/-- **The theorem of 107zzl**: at most three exceptional bases, at most two from fifteen bases on. -/
def AtMost : Prop := ∀ (V : Type) [Fintype V] (x : V → E), RayCritical x → Fintype.card V ≤ 30 →
  #{t ∈ bases (orthGraph x) | Exceptional x t} ≤ 3 ∧ (15 ≤ #(bases (orthGraph x)) → #{t ∈ bases (orthGraph x) | Exceptional x t} ≤ 2)

/-- **107zzi, one case**: private rays at fourteen bases. -/
def PrivateAtFourteen : Prop := ∀ (V : Type) [Fintype V] (x : V → E), RayCritical x → Fintype.card V ≤ 30 → #(bases (orthGraph x)) = 14 → ∀ v, mul (orthGraph x) v = 1 → Generated x v

/-! ### Exceptional bases can be omitted alone -/

/-- **Every exceptional base is the only miss of some selection** (one private ray suffices). -/
theorem omitted (rc : RayCritical x) {t : Finset V} (ht : t ∈ bases (orthGraph x)) {a : V} (at' : a ∈ t) (one : mul (orthGraph x) a = 1) : Missable x t := by
  obtain ⟨c, -, h1, h2⟩ := rc.needed a
  refine ⟨ht, univ.filter fun w => w ∈ c, fun p hp q hq pq o => h1 p (mem_filter.1 hp).2 q (mem_filter.1 hq).2 ⟨pq, o⟩, fun s hs st => ?_⟩
  obtain ⟨w, ws, wc⟩ := h2 s hs fun k => st (SevenChoices.unique one hs ht k at')
  exact ⟨w, ws, mem_filter.2 ⟨mem_univ _, wc⟩⟩

/-! ### Rows: section 1 and the second test of section 2 -/

/-- **A row** for a list `K` of exceptional bases: an independent selection without rays of `K` that meets all other bases. -/
def Row (x : V → E) (K : Finset (Finset V)) (S : Finset V) : Prop := Indep x S ∧ (∀ t ∈ K, ∀ a ∈ t, a ∉ S) ∧ ∀ s ∈ bases (orthGraph x), s ∉ K → ∃ a ∈ s, a ∈ S

/-- The contacts: neighbours of the base outside it. -/
def Contact (x : V → E) (t : Finset V) (w : V) : Prop := w ∉ t ∧ ∃ a ∈ t, (orthGraph x).Adj a w

/-- **Every row contains a whole group of contacts.** -/
theorem row_group (Z : ForcedOne.OneNeeds 25) (ks : IsKS x) (n30 : Fintype.card V ≤ 30) {K : Finset (Finset V)} (hK : ∀ t ∈ K, Exceptional x t) {S : Finset V} (h : Row x K S) : ∃ t ∈ K, ∀ w, Contact x t w → w ∈ S := by
  obtain ⟨ind, off, hit⟩ := h
  by_contra k; push Not at k
  have pick : ∀ t, ∃ a, t ∈ K → a ∈ t ∧ ∀ w ∈ S, ¬(orthGraph x).Adj a w := fun t => by
    by_cases ht : t ∈ K
    · obtain ⟨w, ⟨wt, a, at', aw⟩, wS⟩ := k t ht
      refine ⟨a, fun _ => ⟨at', fun b bS ab => ?_⟩⟩
      obtain ⟨F, u, r, e, -⟩ := exc_data (hK t ht)
      have a' := at'; rw [← r] at a'
      obtain ⟨i, -, rfl⟩ := mem_image.1 a'
      have only : ∀ b, (orthGraph x).Adj (F i) b → b ∉ t → b = u i := fun b hb bt => by
        rcases (e.nbr i b).1 hb with q | ⟨j, -, q⟩
        · exact q
        · exact absurd (by rw [← q, ← r]; exact mem_rg F j) bt
      have bt : b ∉ t := fun q => off t ht b q bS
      exact wS (by rw [only w aw wt, ← only b ab bt]; exact bS)
    · obtain ⟨t', ht', -⟩ : ∃ t' ∈ K, True := by
        by_contra q; push Not at q
        exact no_ks ks (c := S) (fun a ha b hb => not_adj ind ha hb) fun s hs => hit s hs fun m => (q s m).elim
      obtain ⟨w, -, -⟩ := k t' ht'
      exact ⟨w, fun q => absurd q ht⟩
  choose p hp using pick
  refine no_ks ks (c := (S : Set V) ∪ {a | ∃ t ∈ K, p t = a}) ?_ fun s hs => ?_
  · rintro a (ha | ⟨t, ht, rfl⟩) b (hb | ⟨t', ht', rfl⟩) ab
    · exact not_adj ind ha hb ab
    · exact (hp t' ht').2 a ha ab.symm
    · exact (hp t ht).2 b hb ab
    · obtain ⟨F, u, r, e, -⟩ := exc_data (hK t ht)
      obtain ⟨G, w, r', e', -⟩ := exc_data (hK t' ht')
      have m := (hp t ht).1; have m' := (hp t' ht').1
      have n : t ≠ t' := by rintro rfl; exact ab.ne rfl
      generalize p t = y at m ab; generalize p t' = y' at m' ab
      rw [← r] at m; rw [← r'] at m'
      obtain ⟨i, -, q⟩ := mem_image.1 m; obtain ⟨j, -, q'⟩ := mem_image.1 m'
      rw [← q, ← q'] at ab
      exact no_contact Z ks n30 e e' (by rw [r, r']; exact n) i j ab
  · by_cases q : s ∈ K
    · exact ⟨p s, (hp s q).1, Or.inr ⟨s, q, rfl⟩⟩
    · obtain ⟨a, h1, h2⟩ := hit s hs q; exact ⟨a, h1, Or.inl h2⟩

/-- Leaving the rays of `K` out of a selection that meets all bases outside `K` gives a row. -/
theorem to_row {K : Finset (Finset V)} (hK : ∀ t ∈ K, Exceptional x t) {S : Finset V} (ind : Indep x S) (hit : ∀ s ∈ bases (orthGraph x), s ∉ K → ∃ a ∈ s, a ∈ S) : Row x K (S.filter fun a => ∀ t ∈ K, a ∉ t) := by
  refine ⟨fun a ha b hb => ind a (mem_filter.1 ha).1 b (mem_filter.1 hb).1, fun t ht a at' k => (mem_filter.1 k).2 t ht at', fun s hs n => ?_⟩
  obtain ⟨a, as, aS⟩ := hit s hs n
  refine ⟨a, as, mem_filter.2 ⟨aS, fun t ht at' => n ?_⟩⟩
  rw [SevenChoices.unique ((hK t ht).2 a at').1 hs (hK t ht).1 as at']; exact ht

/-- **Each group occurs in some row.** -/
theorem group_occurs (Z : ForcedOne.OneNeeds 25) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30) {K : Finset (Finset V)} (hK : ∀ t ∈ K, Exceptional x t) {t : Finset V} (ht : t ∈ K) : ∃ S, Row x K S ∧ ∀ w, Contact x t w → w ∈ S := by
  obtain ⟨F, u, r, e, -⟩ := exc_data (hK t ht)
  have tB := (hK t ht).1
  have m0 : F 0 ∈ t := by rw [← r]; exact mem_rg F 0
  obtain ⟨-, S, ind, hit⟩ := omitted rc tB m0 ((hK t ht).2 _ m0).1
  obtain ⟨-, inS⟩ := contacts_in rc.ks e ind (by rw [r]; exact hit)
  refine ⟨_, to_row hK ind fun s hs n => hit s hs fun q => n (q ▸ ht), fun w ⟨wt, a, at', aw⟩ => mem_filter.2 ⟨?_, fun s hs ws => ?_⟩⟩
  · rw [← r] at at'; obtain ⟨i, -, rfl⟩ := mem_image.1 at'
    rcases (e.nbr i w).1 aw with q | ⟨j, -, q⟩
    · rw [q]; exact inS i
    · exact absurd (by rw [← q, ← r]; exact mem_rg F j) wt
  · by_cases q : s = t
    · exact wt (q ▸ ws)
    · obtain ⟨G, g, r', e', -⟩ := exc_data (hK s hs)
      rw [← r] at at'; obtain ⟨i, -, rfl⟩ := mem_image.1 at'
      rw [← r'] at ws; obtain ⟨j, -, rfl⟩ := mem_image.1 ws
      exact no_contact Z rc.ks n30 e e' (by rw [r, r']; exact Ne.symm q) i j aw

/-- **The second test of section 2**: for three or more exceptional bases the rows that do not contain all contacts of a given one have empty intersection. -/
theorem second_test (Z : ForcedOne.OneNeeds 25) (ks : IsKS x) (n30 : Fintype.card V ≤ 30) {K : Finset (Finset V)} (hK : ∀ t ∈ K, Exceptional x t) (three : 3 ≤ #K) {t : Finset V} (ht : t ∈ K) (w : V) :
    ∃ S, Row x K S ∧ w ∉ S ∧ ∃ a, Contact x t a ∧ a ∉ S := by
  obtain ⟨s, hs, s', hs', ss⟩ := one_lt_card.1 (show 1 < #(K.erase t) by rw [card_erase_of_mem ht]; omega)
  obtain ⟨st, sK⟩ := mem_erase.1 hs; obtain ⟨st', sK'⟩ := mem_erase.1 hs'
  obtain ⟨F, u, r, e, -⟩ := exc_data (hK s sK)
  obtain ⟨G, g, r', e', -⟩ := exc_data (hK s' sK')
  obtain ⟨c, c1, -, c3, c4⟩ := with_zero Z ks n30 e e' (by rw [r, r']; exact ss) w
  rw [r, r'] at c3
  let S : Finset V := univ.filter fun a => a ∈ c
  have mS : ∀ {a}, a ∈ S ↔ a ∈ c := by simp [S]
  refine ⟨_, to_row hK (S := S) (fun a ha b hb ab o => c1 a (mS.1 ha) b (mS.1 hb) ⟨ab, o⟩) fun q hq n => ?_, fun k => c4 (mS.1 (mem_filter.1 k).1), ?_⟩
  · obtain ⟨a, h1, h2⟩ := c3 q hq (fun k => n (k ▸ sK)) fun k => n (k ▸ sK')
    exact ⟨a, h1, mS.2 h2⟩
  · obtain ⟨a, h1, h2⟩ := c3 t (hK t ht).1 (Ne.symm st) (Ne.symm st')
    obtain ⟨H, h, r2, e2, o2⟩ := exc_data (hK t ht)
    rw [← r2] at h1; obtain ⟨i, -, rfl⟩ := mem_image.1 h1
    have ad := (e2.nbr i (h i)).2 (Or.inl rfl)
    exact ⟨h i, ⟨o2 i, H i, by rw [← r2]; exact mem_rg H i, ad⟩, fun k => c1 _ h2 _ (mS.1 (mem_filter.1 k).1) ad⟩

/-! ### Prescribing a ray -/

/-- From a selection with `v` in it that misses only the base `t`, not exceptional, to generation. -/
theorem generated (O : Theorem107zzk) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30) {t : Finset V} (nex : ¬Exceptional x t) (tB : t ∈ bases (orthGraph x)) {S : Finset V} (ind : Indep x S) (vS : v ∈ S) (hit : ∀ s ∈ bases (orthGraph x), s ≠ t → ∃ a ∈ s, a ∈ S) : Generated x v := by
  have miss := missed rc.ks ind hit
  refine ⟨S, ind, vS, ⟨t, tB, miss, hit⟩, ?_⟩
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
  refine (O V x (S : Set V) _ rc n30 f).resolve_right fun k => ?_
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

/-- **The consequence of 107zzl**: every ray with at most thirteen bases off it is in an independent selection that misses exactly one base and generates all rays. -/
theorem prescribed (O : Theorem107zzk) (M : AtMost) (P : PrivateAtFourteen) (rc : RayCritical x) (n30 : Fintype.card V ≤ 30) (v : V) (off : #(bases (orthGraph x)) ≤ 13 + mul (orthGraph x) v) : Generated x v := by
  have ks := rc.ks
  have hx : BowTies.IsRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  obtain ⟨m3, m2⟩ := M V x rc n30
  by_cases sp : #(bases (orthGraph x)) = 14 ∧ mul (orthGraph x) v = 1
  · exact P V x rc n30 sp.1 v sp.2
  have r1 : 1 ≤ mul (orthGraph x) v := by
    obtain ⟨t, ht, vt⟩ := SixUntouched.covered_of rc v
    exact card_pos.2 ⟨t, mem_filter.2 ⟨ht, vt⟩⟩
  set B := bases (orthGraph x) with hB
  have on : ∀ t, On x (x v) t ↔ v ∈ t := fun t => by
    constructor
    · rintro ⟨w, wt, k, e⟩
      by_contra n
      exact ks.not_parallel w v (fun q => n (q ▸ wt)) k e
    · exact fun h => ⟨v, h, 1, (one_smul _ _).symm⟩
  have tot : ∑ t ∈ B with ¬On x (x v) t, (if Exceptional x t then 2 else 1) ≤ 15 := by
    have e : ∀ t, (if Exceptional x t then 2 else 1) = 1 + if Exceptional x t then 1 else 0 := fun t => by split_ifs <;> rfl
    rw [sum_congr rfl fun t _ => e t, sum_add_distrib, ← card_eq_sum_ones, ← card_filter]
    have a := card_filter_add_card_filter_not (s := B) fun t => On x (x v) t
    have b : #{t ∈ B | On x (x v) t} = mul (orthGraph x) v := by unfold mul; congr 1; ext t; simp only [mem_filter, on]; rfl
    have c : #{t ∈ {t ∈ B | ¬On x (x v) t} | Exceptional x t} ≤ #{t ∈ B | Exceptional x t} := card_le_card fun t ht => by
      obtain ⟨h1, h2⟩ := mem_filter.1 ht; exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
    by_cases h : 15 ≤ #B
    · have := m2 h; omega
    · omega
  obtain ⟨S, ind, perp, onS, small⟩ := protect hx (ks.ne_zero v) (fun t => if Exceptional x t then 2 else 1) (fun t => by beta_reduce; split_ifs <;> norm_num) tot
  obtain ⟨t₀, tB, tS⟩ : ∃ t ∈ B, ∀ a ∈ t, a ∉ S := by
    by_contra k; push Not at k
    exact no_ks ks (c := S) (fun a ha b hb => not_adj ind ha hb) k
  have tOn : ¬On x (x v) t₀ := fun o => by obtain ⟨v, a, b⟩ := onS t₀ tB o; exact tS v a b
  have t0m : t₀ ∈ ({t ∈ B | ¬On x (x v) t ∧ ∀ v ∈ t, v ∉ S} : Finset (Finset V)) := mem_filter.2 ⟨tB, tOn, tS⟩
  have mis : ∀ s ∈ B, s ≠ t₀ → ∃ a ∈ s, a ∈ S := fun s sB st => by
    by_contra k; push Not at k
    have sOn : ¬On x (x v) s := fun o => by obtain ⟨v, a, b⟩ := onS s sB o; exact k v a b
    have sub : ({s, t₀} : Finset (Finset V)) ⊆ {t ∈ B | ¬On x (x v) t ∧ ∀ v ∈ t, v ∉ S} := by
      intro r hr; rcases mem_insert.1 hr with rfl | hr
      · exact mem_filter.2 ⟨sB, sOn, k⟩
      · rw [mem_singleton.1 hr]; exact t0m
    have := (sum_le_sum_of_subset (f := fun t => if Exceptional x t then 2 else 1) sub).trans small
    rw [sum_pair st] at this
    split_ifs at this <;> omega
  have nex : ¬Exceptional x t₀ := fun ex => by
    have := (single_le_sum (f := fun t => if Exceptional x t then 2 else 1) (fun _ _ => Nat.zero_le _) t0m).trans small
    rw [ite_eq_left ex] at this; omega
  refine generated O rc n30 nex tB (S := insert v S) (fun a ha b hb ab => ?_) (mem_insert_self _ _) fun s sB st => (mis s sB st).imp fun a k => ⟨k.1, mem_insert_of_mem k.2⟩
  rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
  exacts [absurd rfl ab, perp b hb, by rw [real_inner_comm]; exact perp a (by assumption), ind a ha b hb ab]
end LimitedExceptional
