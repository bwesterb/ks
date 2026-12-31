import FourPairContexts.Statement
import ClosedNeighbourhood.Main

/-!
# Section 1: the table

* `one_ordinary`: an extra neighbour of `X` has at most one ordinary mate, and with one it has no other extra neighbour than `X`.
* `one_such`: at most one extra neighbour of `X` has one.
* `repeated_count`: (rays that repeat among the full bases) + (sum of the four `q`) = 4;  `repeated_le`: at most two repeat.
* `table`: the three rows.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports ActiveProblem
open QuadrantSwitches (ks_cannotBeZero)

set_option linter.unusedSectionVars false

namespace FourPairContexts

variable {V : Type} [Fintype V] {x : V → E} {o y : V}

local notation "𝔾" => orthGraph x

lemma mem_mates {h u : V} : u ∈ ordinaryMates x h ↔ Mate 𝔾 h u ∧ mul 𝔾 u = 2 := by unfold ordinaryMates; simp
lemma mem_extra {h : V} : h ∈ extraNbrs x o ↔ Extra 𝔾 o h := by unfold extraNbrs; simp

lemma cost_ordinary {h u : V} (hu : u ∈ ordinaryMates x h) : TwoThreefold.cost 𝔾 h u = 1 := by
  obtain ⟨h1, h2⟩ := mem_mates.1 hu
  unfold TwoThreefold.cost; rw [ite_eq_left h1.2, h2]

section general
variable (hK : IsKS x)
include hK

/-- **General**: for an extra pair `o`, `h`: `r(o) + q(h) + (other extra neighbours) ≤ k(h)`; every ray in a base. -/
theorem load_ge (h1 : ∀ v, 1 ≤ mul 𝔾 v) (h3 : mul 𝔾 o ≠ 2) {h : V} (oh : Extra 𝔾 o h) :
    mul 𝔾 o + q x h + (Finset.univ.filter fun u => Extra 𝔾 h u ∧ u ≠ o).card ≤ load 𝔾 h := by
  have e1 : o ∉ ordinaryMates x h := fun m => h3 (mem_mates.1 m).2
  have e2 : Disjoint (ordinaryMates x h) (Finset.univ.filter fun u => Extra 𝔾 h u ∧ u ≠ o) :=
    Finset.disjoint_left.2 fun u a b => (Finset.mem_filter.1 b).2.1.2 (mem_mates.1 a).1.2
  have e3 : o ∉ ordinaryMates x h ∪ Finset.univ.filter fun u => Extra 𝔾 h u ∧ u ≠ o := by simp [e1]
  unfold load
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (s := insert o (ordinaryMates x h ∪ Finset.univ.filter fun u => Extra 𝔾 h u ∧ u ≠ o)) fun u hu => ?_)
  · rw [Finset.sum_insert e3, Finset.sum_union e2, Finset.sum_congr rfl fun u hu => cost_ordinary hu, Finset.sum_const, smul_eq_mul, mul_one, add_assoc]
    have c : TwoThreefold.cost 𝔾 h o = mul 𝔾 o := by unfold TwoThreefold.cost; exact ite_eq_right fun t => oh.2 (together_symm t)
    rw [c]
    refine Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun u hu => ?_
    have := (Finset.mem_filter.1 hu).2.1.2
    unfold TwoThreefold.cost; rw [ite_eq_right this]; exact h1 u
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact oh.1.symm
    rcases Finset.mem_union.1 hu with hu | hu
    · exact (mem_mates.1 hu).1.1
    · exact (Finset.mem_filter.1 hu).2.1.1

/-- **General form of "3 + q(h) ≤ k(h) ≤ 8 - k(X)"**: any Kochen-Specker system with `T` bases and every ray in a base, any ray `o` that is not in exactly two
bases, and an extra neighbour `h` of `o`: `r(o) + k(o) + q(h) + (extra neighbours of h other than o) + 4 ≤ T`. -/
theorem one_ordinary_general (h1 : ∀ v, 1 ≤ mul 𝔾 v) (h3 : mul 𝔾 o ≠ 2) {h : V} (oh : Extra 𝔾 o h) :
    mul 𝔾 o + load 𝔾 o + q x h + (Finset.univ.filter fun u => Extra 𝔾 h u ∧ u ≠ o).card + 4 ≤ (bases 𝔾).card := by
  have a := load_ge hK h1 h3 oh
  have b := pair_load_bound hK oh.1 oh.2
  omega

omit hK in
lemma base_iff {t : Finset V} : Exchange.IsBase x t ↔ t ∈ bases 𝔾 := SimpleGraph.mem_cliqueFinset_iff.symm

omit hK in
lemma through_card (h : V) : (Cutting.through x h).card = mul 𝔾 h := by
  unfold mul SixResidual.times
  congr 1; ext t
  rw [ClosedNeighbourhood.mem_through, Finset.mem_filter, base_iff]

omit hK in
lemma cutting_card : (Cutting.bases x).card = (bases 𝔾).card := by
  congr 1; ext t; rw [ClosedNeighbourhood.mem_bases, base_iff]

end general

section case
variable (C : Case x o y)
include C

lemma Case.setting : Setting x o := .of_one_mate C.twelve.ks C.twelve.twelve C.three C.low C.mate C.only
lemma Case.rays : BowTies.IsRays x := (ks_cannotBeZero C.twelve.ks o).1
lemma Case.extra_ne {h : V} (oh : Extra 𝔾 o h) : h ≠ y := by rintro rfl; exact oh.2 C.mate.2
lemma Case.extra_one {h : V} (oh : Extra 𝔾 o h) : mul 𝔾 h = 1 := C.only h oh.1 (C.extra_ne oh)

/-- **"3 + q(h) ≤ k(h) ≤ 8 - k(X) = 4"**: an extra neighbour `h` of `X` has at most one ordinary mate; if it has one, `X` is its only extra neighbour. -/
theorem one_ordinary {h : V} (oh : Extra 𝔾 o h) : q x h ≤ 1 ∧ (q x h = 1 → ∀ u, Extra 𝔾 h u → u = o) := by
  have a := load_ge C.twelve.ks C.twelve.one_le (by rw [C.three]; norm_num) oh
  have b := pair_load_bound C.twelve.ks oh.1 oh.2
  rw [C.twelve.twelve, C.four] at b
  rw [C.three] at a
  refine ⟨by omega, fun h1 u hu => ?_⟩
  by_contra n
  have : 0 < (Finset.univ.filter fun u => Extra 𝔾 h u ∧ u ≠ o).card := Finset.card_pos.2 ⟨u, by simp [hu, n]⟩
  omega

/-- Such an `h` has exactly three neighbours. -/
lemma pointsTo {h : V} (oh : Extra 𝔾 o h) (h1 : q x h = 1) : ClosedNeighbourhood.PointsTo x h o := by
  have hx := C.rays
  have m := C.extra_one oh
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 m
  have mt : ∀ s, s ∈ bases 𝔾 ∧ h ∈ s ↔ s = t := fun s => by
    rw [← Finset.mem_singleton, ← ht]; unfold bases; simp
  obtain ⟨tb, th⟩ := (mt t).2 rfl
  have ot : o ∉ t := fun a => oh.2 ⟨t, tb, a, th⟩
  have e : OneSide.horizontal x h = ↑(insert o (t.erase h)) := by
    ext u
    simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro hu
      have a : (𝔾).Adj h u := (adj_iff hx).2 hu
      by_cases tg : Together 𝔾 h u
      · obtain ⟨s, s1, s2, s3⟩ := tg
        obtain rfl := (mt s).1 ⟨s1, s2⟩
        exact Or.inr ⟨s3, a.ne'⟩
      · exact Or.inl ((one_ordinary C oh).2 h1 u ⟨a, tg⟩)
    · rintro (rfl | ⟨u1, u2⟩)
      · exact oh.1.symm.2
      · exact ((mem_bases.1 tb).1 h th u u1 (Ne.symm u2)).2
  refine ⟨(through_card h).trans m, ?_, oh.1.symm.2, fun s hs a => ?_⟩
  · rw [e, Set.ncard_coe_finset, Finset.card_insert_of_notMem (fun a => ot (Finset.mem_of_mem_erase a)), Finset.card_erase_of_mem th, (mem_bases.1 tb).2]
  · have hs := ClosedNeighbourhood.mem_through.1 hs
    exact oh.2 ⟨s, base_iff.1 hs.1, a, hs.2⟩

/-- **"At most one private h can have this property."**  From 058, section 4, at `X`: the neighbour `Y`, in two bases, survives the deletion. -/
theorem one_such {h h' : V} (oh : Extra 𝔾 o h) (oh' : Extra 𝔾 o h') (h1 : q x h = 1) (h1' : q x h' = 1) : h = h' := by
  have r := (ClosedNeighbourhood.pointers_le ⟨C.twelve.ks, C.twelve.critical⟩ o).2 y C.mate.1.2 fun p => by
    have := p.priv; rw [through_card, C.two] at this; omega
  rw [through_card, C.two] at r
  rw [cutting_card, C.twelve.twelve] at r
  have r' : {h | ClosedNeighbourhood.PointsTo x h o}.ncard ≤ 1 := by omega
  exact (Set.ncard_le_one (Set.toFinite _)).1 r' h (pointsTo C oh h1) h' (pointsTo C oh' h1')

/-- `Y` has at most two ordinary mates: those in its base away from `X`. -/
theorem mate_le : q x y ≤ 2 := by
  obtain ⟨s, s1, s2, s3⟩ := C.mate.2
  have c : ((bases 𝔾).filter fun t => y ∈ t).card = 2 := C.two
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (show (((bases 𝔾).filter fun t => y ∈ t).erase s).card = 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨s1, s3⟩), c])
  have mt : t ∈ ((bases 𝔾).filter fun t => y ∈ t).erase s := by rw [ht]; simp
  obtain ⟨-, mt⟩ := Finset.mem_erase.1 mt
  obtain ⟨tb, ty⟩ := Finset.mem_filter.1 mt
  have : ordinaryMates x y ⊆ t.erase y := fun u hu => by
    obtain ⟨⟨h1, r, r1, r2, r3⟩, h2⟩ := mem_mates.1 hu
    refine Finset.mem_erase.2 ⟨h1.ne', ?_⟩
    by_cases e : r = s
    · subst e
      have ou : o ≠ u := by rintro rfl; rw [C.three] at h2; omega
      have := C.only u ((mem_bases.1 r1).1 o s2 u r3 ou) h1.ne'
      omega
    · have : r ∈ ((bases 𝔾).filter fun t => y ∈ t).erase s := Finset.mem_erase.2 ⟨e, Finset.mem_filter.2 ⟨r1, r2⟩⟩
      rw [ht, Finset.mem_singleton] at this
      exact this ▸ r3
  have := Finset.card_le_card this
  rw [Finset.card_erase_of_mem ty, (mem_bases.1 tb).2] at this
  exact this

/-- The ordinary rays of the nine bases: in two bases and active. -/
lemma ordinary_iff' {v : V} : v ∈ ordinary x o ↔ mul 𝔾 v = 2 ∧ Act 𝔾 o v := by
  rw [ActiveProblem.mem_ordinary]
  constructor
  · intro h
    have n : v ≠ o := by rintro rfl; rw [mulAway_pole] at h; omega
    have a : ¬(𝔾).Adj o v := fun a => by have := C.setting.once v a; omega
    exact ⟨by rwa [← mulAway_active n a], n, a⟩
  · rintro ⟨h, n, a⟩; rwa [mulAway_active n a]

theorem four_ordinary : (ordinary x o).card = 4 :=
  ordinary_one_mate C.twelve.twelve C.three C.low C.order C.mate C.two C.only

/-- The rays `h` of the four contexts: `Y` and the extra neighbours of `X`. -/
noncomputable def heads (x : V → E) (o y : V) : Finset V := insert y (extraNbrs x o)

omit C in
lemma mem_heads {h : V} : h ∈ heads x o y ↔ h = y ∨ Extra 𝔾 o h := by unfold heads; rw [Finset.mem_insert, mem_extra]

lemma head_adj {h : V} (hh : h ∈ heads x o y) : (𝔾).Adj o h := by
  rcases mem_heads.1 hh with rfl | h
  exacts [C.mate.1, h.1]

/-- The ordinary mates of `Y` and of the extra neighbours of `X` are active. -/
lemma mates_active {h u : V} (hh : h ∈ heads x o y) (hu : u ∈ ordinaryMates x h) : u ∈ ordinary x o := by
  obtain ⟨⟨a, t⟩, m⟩ := mem_mates.1 hu
  refine (ordinary_iff' C).2 ⟨m, by rintro rfl; rw [C.three] at m; omega, fun ou => ?_⟩
  rcases mem_heads.1 hh with rfl | oh
  · rw [C.only u ou a.ne'] at m; omega
  · exact oh.2 ⟨_, triangle oh.1 ou a, by simp, by simp⟩

/-- "No active ray can be a mate of two inactive slots." -/
lemma mates_disjoint {h h' : V} (hh : h ∈ heads x o y) (hh' : h' ∈ heads x o y) (n : h ≠ h') : Disjoint (ordinaryMates x h) (ordinaryMates x h') :=
  Finset.disjoint_left.2 fun _ a b => n (normal_unique C.rays ((ordinary_iff' C).1 (mates_active C hh a)).2.1 (head_adj C hh') (mem_mates.1 b).1.1.symm
    (head_adj C hh) (mem_mates.1 a).1.1.symm)

lemma free_card : (free 𝔾 o).card = 5 := by
  have := untouched_count C.rays o
  rw [C.four, C.three, C.twelve.twelve] at this; omega

/-- **"At most two rays repeat in the full bases"** (051l, section 3). -/
theorem repeated_le : (repeated x o).card ≤ 2 := by
  have hT := QuadrantSwitches.allBases_bases x
  have := QuadrantSwitches.two_repeated C.rays hT (C.rays.ne_zero o) (ks_cannotBeZero C.twelve.ks o).2.blocks (by rw [← free_eq C.rays]; exact free_card C)
  refine le_trans (le_of_eq ?_) this
  congr 1; ext v
  unfold repeated
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
  rw [mult_free C.rays]

/-- An ordinary ray repeats among the full bases, or it is a mate of one of the four; not both. -/
lemma repeated_eq : repeated x o = ordinary x o \ (heads x o y).biUnion (ordinaryMates x) := by
  ext v
  unfold repeated
  rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
  have sub : (free 𝔾 o).filter (fun t => v ∈ t) ⊆ (bases 𝔾).filter fun t => v ∈ t := fun t ht => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨(mem_free.1 h1).1, h2⟩
  have c : ((bases 𝔾).filter fun t => v ∈ t).card = mul 𝔾 v := rfl
  constructor
  · rintro ⟨-, h⟩
    have n : v ≠ o := by
      rintro rfl
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < ((free 𝔾 v).filter fun t => v ∈ t).card)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      obtain ⟨h1, h3⟩ := mem_free.1 h1
      obtain ⟨w, w1, w2, -⟩ := third h1 v v
      exact h3 w w1 ((mem_bases.1 h1).1 v h2 w w1 w2.symm)
    have a : ¬(𝔾).Adj o v := fun a => by
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < ((free 𝔾 o).filter fun t => v ∈ t).card)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      exact (mem_free.1 h1).2 v h2 a
    have l := Finset.card_le_card sub
    have m : mul 𝔾 v = 2 := by rcases C.low v n with e | e <;> omega
    refine ⟨(ordinary_iff' C).2 ⟨m, n, a⟩, ?_⟩
    rintro ⟨h', hh, hv⟩
    obtain ⟨⟨-, t, t1, t2, t3⟩, -⟩ := mem_mates.1 hv
    have e := Finset.eq_of_subset_of_card_le sub (by omega)
    have : t ∈ (free 𝔾 o).filter fun t => v ∈ t := by rw [e]; exact Finset.mem_filter.2 ⟨t1, t3⟩
    exact (mem_free.1 (Finset.mem_filter.1 this).1).2 h' t2 (head_adj C hh)
  · rintro ⟨h, hn⟩
    obtain ⟨m, n, a⟩ := (ordinary_iff' C).1 h
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← m, ← c]
    refine Finset.card_le_card fun t ht => ?_
    obtain ⟨tb, vt⟩ := Finset.mem_filter.1 ht
    refine Finset.mem_filter.2 ⟨mem_free.2 ⟨tb, fun p pt op => hn ?_⟩, vt⟩
    have pv : p ≠ v := by rintro rfl; exact a op
    refine ⟨p, mem_heads.2 ?_, mem_mates.2 ⟨⟨(mem_bases.1 tb).1 p pt v vt pv, t, tb, pt, vt⟩, m⟩⟩
    by_contra! k
    have o1 := C.only p op k.1
    have tg : Together 𝔾 o p := by by_contra g; exact k.2 ⟨op, g⟩
    obtain ⟨s, s1, s2, s3⟩ := tg
    have := Finset.card_le_one.1 (show ((bases 𝔾).filter fun t => p ∈ t).card ≤ 1 from o1.le) s (Finset.mem_filter.2 ⟨s1, s3⟩) t (Finset.mem_filter.2 ⟨tb, pt⟩)
    subst this
    exact a ((mem_bases.1 s1).1 o s2 v vt n.symm)

/-- **The last column of the table**: (rays repeating among the full bases) + (sum of the four `q`) = 4. -/
theorem repeated_count : (repeated x o).card + (q x y + ∑ h ∈ extraNbrs x o, q x h) = 4 := by
  have sub : (heads x o y).biUnion (ordinaryMates x) ⊆ ordinary x o := Finset.biUnion_subset.2 fun h hh u hu => mates_active C hh hu
  have ny : y ∉ extraNbrs x o := fun h => (C.extra_ne (mem_extra.1 h)) rfl
  have a := Finset.card_sdiff_add_card_eq_card sub
  rw [← repeated_eq C, four_ordinary C, Finset.card_biUnion fun h hh h' hh' n => mates_disjoint C hh hh' n] at a
  unfold heads at a
  rwa [Finset.sum_insert ny] at a

/-- `X` has three extra neighbours. -/
theorem extra_card : (extraNbrs x o).card = 3 := by
  have a := slots_count C.rays C.mate C.two C.only
  rw [slots_eq_load C.rays, C.four] at a
  have : (extraNbrs x o).card = extraDeg 𝔾 o := by unfold extraNbrs extraDeg; congr!
  omega

/-- Sums of `q` over the three extra neighbours. -/
lemma sum_le_one : ∑ h ∈ extraNbrs x o, q x h ≤ 1 := by
  by_cases e : ∃ h ∈ extraNbrs x o, q x h = 1
  · obtain ⟨h, h1, h2⟩ := e
    rw [Finset.sum_eq_single_of_mem h h1 fun h' h1' n => ?_, h2]
    have := (one_ordinary C (mem_extra.1 h1')).1
    by_contra k
    exact n (one_such C (mem_extra.1 h1') (mem_extra.1 h1) (by omega) h2)
  · push Not at e
    rw [Finset.sum_eq_zero fun h hh => ?_]
    · norm_num
    · have := (one_ordinary C (mem_extra.1 hh)).1
      have := e h hh; omega

/-- **The table of section 1.**  `X` has three extra neighbours; `(q(Y); the other three q; repeated rays)` is `(1; 1,0,0; 2)`, `(2; 0,0,0; 2)` or `(2; 1,0,0; 1)`.
"1,0,0" is stated as: exactly one extra neighbour has `q = 1`, all others `q = 0`. -/
theorem table : (extraNbrs x o).card = 3 ∧
    ((q x y = 1 ∧ (∃ h ∈ extraNbrs x o, q x h = 1 ∧ ∀ h' ∈ extraNbrs x o, h' ≠ h → q x h' = 0) ∧ (repeated x o).card = 2) ∨
     (q x y = 2 ∧ (∀ h ∈ extraNbrs x o, q x h = 0) ∧ (repeated x o).card = 2) ∨
     (q x y = 2 ∧ (∃ h ∈ extraNbrs x o, q x h = 1 ∧ ∀ h' ∈ extraNbrs x o, h' ≠ h → q x h' = 0) ∧ (repeated x o).card = 1)) := by
  have a := repeated_count C
  have b := repeated_le C
  have c := sum_le_one C
  have d := mate_le C
  refine ⟨extra_card C, ?_⟩
  have key : ∑ h ∈ extraNbrs x o, q x h = 1 → ∃ h ∈ extraNbrs x o, q x h = 1 ∧ ∀ h' ∈ extraNbrs x o, h' ≠ h → q x h' = 0 := fun e => by
    obtain ⟨h, h1, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [e]; norm_num : ∑ h ∈ extraNbrs x o, q x h ≠ 0)
    have h3 : q x h = 1 := by have := (one_ordinary C (mem_extra.1 h1)).1; omega
    refine ⟨h, h1, h3, fun h' h1' n => ?_⟩
    have := (one_ordinary C (mem_extra.1 h1')).1
    by_contra k
    exact n (one_such C (mem_extra.1 h1') (mem_extra.1 h1) (by omega) h3)
  rcases (by omega : ∑ h ∈ extraNbrs x o, q x h = 0 ∨ ∑ h ∈ extraNbrs x o, q x h = 1) with e | e
  · exact Or.inr (Or.inl ⟨by omega, fun h hh => Finset.sum_eq_zero_iff.1 e h hh, by omega⟩)
  · rcases (by omega : q x y = 1 ∨ q x y = 2) with e' | e'
    · exact Or.inl ⟨e', key e, by omega⟩
    · exact Or.inr (Or.inr ⟨e', key e, by omega⟩)

end case
end FourPairContexts
