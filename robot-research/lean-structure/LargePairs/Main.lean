import LargePairs.Hand
import TwoThreefold.Main

/-! # The theorem of 057zk

`centres`: section 2; `seven_critical`: section 1 with the runs; `twoRays`: the statement `NineOff.TwoRays`. -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together mem_bases triangle third close base_eq)
open CommonMate (Extra Act Mate share extraDeg)
open TwoHighStars (Interiors sharedMates)
open OneCut (RayCritical)
open NineOff (numB)
open EightOffFrame (off)

namespace LargePairs

variable {V : Type} [Fintype V] {x : V → E} {u v : V}

theorem share_le (u v : V) : share (orthGraph x) u v ≤ 1 := by unfold share; split_ifs <;> omega

theorem share_one {y : V} (m : Mate (orthGraph x) u y) (a : (orthGraph x).Adj v y) : share (orthGraph x) u v = 1 := if_pos ⟨y, m, a⟩

theorem share_get (e : share (orthGraph x) u v = 1) : ∃ y, Mate (orthGraph x) u y ∧ (orthGraph x).Adj v y := by
  by_contra n; unfold share at e; rw [if_neg n] at e; omega

/-- A neighbour of `u` in a base without `u` is marked, or it is the common perpendicular, a mate of `v`. -/
theorem out_cases (k : Act (orthGraph x) u v) {t : Finset V} (ht : t ∈ bases (orthGraph x)) (ut : u ∉ t) {z : V} (zt : z ∈ t) (a : (orthGraph x).Adj u z) :
    z ∈ marks x u v ∨ (Mate (orthGraph x) v z ∧ v ∈ t) := by
  by_cases vt : v ∈ t
  · right
    have : v ≠ z := by rintro rfl; exact k.2 a
    exact ⟨⟨(mem_bases.1 ht).1 v vt z zt this, t, ht, vt, zt⟩, vt⟩
  · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, t, mem_off.2 ⟨ht, ut, vt⟩, zt⟩)

/-- Each base has at most one contact: `m ≤ c`. -/
theorem marks_le (h : IsKS x) (u v : V) : (marks x u v).card ≤ (EightOffFrame.side x {u, v} u).card := by
  have ex : ∀ z ∈ marks x u v, ∃ t ∈ EightOffFrame.side x {u, v} u, z ∈ t := by
    intro z hz
    obtain ⟨-, a, t, t1, t2⟩ := Finset.mem_filter.1 hz
    exact ⟨t, Finset.mem_filter.2 ⟨t1, z, t2, a⟩, t2⟩
  choose! f f1 f2 using ex
  refine Finset.card_le_card_of_injOn f f1 fun a ha b hb e => ?_
  obtain ⟨t1, t2, -⟩ := mem_off.1 (Finset.mem_filter.1 (f1 a ha)).1
  have f2b := f2 b hb
  have e : f a = f b := e
  rw [← e] at f2b
  exact CommonMate.one_neighbour (EightOffFrame.rays h) t1 t2 (f2 a ha) f2b (Finset.mem_filter.1 ha).2.1 (Finset.mem_filter.1 hb).2.1

/-- **(2), second part**: a shared mate of `u` is marked or is the common perpendicular. -/
theorem shared_le (h : IsKS x) (k : Act (orthGraph x) u v) :
    sharedMates (orthGraph x) u ≤ (marks x u v).card + share (orthGraph x) u v * share (orthGraph x) v u := by
  have key : ∀ z, (orthGraph x).Adj u z → Together (orthGraph x) u z → 2 ≤ mul (orthGraph x) z →
      z ∈ marks x u v ∨ (Mate (orthGraph x) u z ∧ Mate (orthGraph x) v z) := by
    rintro z a ⟨t, t1, t2, t3⟩ m
    rw [NineOff.mul_eq] at m
    obtain ⟨s, hs, sn⟩ := Finset.exists_mem_ne (Nat.lt_of_succ_le m) t
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
    have us : u ∉ s := fun us => sn (base_eq (NineOff.sq h) s1 t1 a.1.symm s2 us t3 t2)
    rcases out_cases k s1 us s2 a with q | q
    exacts [Or.inl q, Or.inr ⟨⟨a, t, t1, t2, t3⟩, q.1⟩]
  by_cases c : ∃ y, Mate (orthGraph x) u y ∧ Mate (orthGraph x) v y
  · obtain ⟨y, y1, y2⟩ := c
    rw [share_one y1 y2.1, share_one y2 y1.1]
    refine (Finset.card_le_card (t := insert y (marks x u v)) fun z hz => ?_).trans (Finset.card_insert_le _ _)
    obtain ⟨-, a, b, m⟩ := Finset.mem_filter.1 hz
    rcases key z a b m with q | ⟨q1, q2⟩
    exacts [Finset.mem_insert_of_mem q, Finset.mem_insert.2 (Or.inl (common h k.1.symm q1.1 q2.1 y1.1 y2.1))]
  · refine (Finset.card_le_card fun z hz => ?_).trans (Nat.le_add_right _ _)
    obtain ⟨-, a, b, m⟩ := Finset.mem_filter.1 hz
    exact (key z a b m).resolve_right fun q => c ⟨z, q⟩

/-- **(1)** from 037b, if at most 22 rays are left. -/
theorem marked_of (C1 : ForcedOne.OneNeeds 23) (hc : RayCritical x) (k : Act (orthGraph x) u v) (n : Fintype.card V ≤ 2 * mul (orthGraph x) u + 22) :
    2 ≤ (marks x u v).card + share (orthGraph x) v u := by
  have h := hc.ks
  by_contra c
  have out : ∀ z, Out x u z → (orthGraph x).Adj u z → z ∈ marks x u v ∨ Mate (orthGraph x) v z := by
    rintro z ⟨t, t1, t2, t3⟩ a
    rcases out_cases k t1 t2 t3 a with q | q
    exacts [Or.inl q, Or.inr q.1]
  -- at most one neighbour is left
  have one : ∀ z, Out x u z → (orthGraph x).Adj u z → ∀ z', Out x u z' → (orthGraph x).Adj u z' → z = z' := by
    intro z o a z' o' a'
    rcases out z o a with q | q <;> rcases out z' o' a' with q' | q'
    · exact Finset.card_le_one.1 (by omega) z q z' q'
    · have := share_one q' a'; have := Finset.card_pos.2 ⟨z, q⟩; omega
    · have := share_one q a; have := Finset.card_pos.2 ⟨z', q'⟩; omega
    · exact common h k.1.symm a q.1 a' q'.1
  have sm : sharedMates (orthGraph x) u ≤ 1 := by
    unfold sharedMates
    refine Finset.card_le_one.2 fun z hz z' hz' => ?_
    have o : ∀ z, (orthGraph x).Adj u z ∧ Together (orthGraph x) u z ∧ 2 ≤ mul (orthGraph x) z → Out x u z := by
      rintro z ⟨a, ⟨t, t1, t2, t3⟩, m⟩
      rw [NineOff.mul_eq] at m
      obtain ⟨s, hs, sn⟩ := Finset.exists_mem_ne (Nat.lt_of_succ_le m) t
      obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
      exact ⟨s, s1, fun us => sn (base_eq (NineOff.sq h) s1 t1 a.1.symm s2 us t3 t2), s2⟩
    have b := (Finset.mem_filter.1 hz).2; have b' := (Finset.mem_filter.1 hz').2
    exact one z (o z b) b.1 z' (o z' b') b'.1
  have ge : 23 + 2 * mul (orthGraph x) u + 1 ≤ Fintype.card V + sharedMates (orthGraph x) u := by
    by_cases q : ∃ w, Out x u w ∧ (orthGraph x).Adj u w
    · obtain ⟨w, w1, w2⟩ := q
      exact left_ge C1 hc w2.1 w1 fun z o a => one z o a w w1 w2
    · obtain ⟨t, t1, t2⟩ := SixUntouched.covered_of hc v
      exact left_ge C1 hc k.1.symm ⟨t, t1, fun ut => not_both k t1 ut t2, t2⟩ fun z o a => absurd ⟨z, o, a⟩ q
  omega

/-- Common part: everything of `Half` but inequality (1). -/
theorem half_of (C : Cited) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (k : Act (orthGraph x) u v)
    (s : mul (orthGraph x) u + mul (orthGraph x) v + 6 = numB x) (m : 2 ≤ (marks x u v).card + share (orthGraph x) v u) : Half x u v :=
  ⟨C.degree x hc.ks u, fun _ _ b B => alone C.plane hc.ks h30 k s b B, contacts C.plane hc.ks h30 k s C.load, fun _ _ b B => contacts' C.plane hc.ks h30 k s C.load b B, m,
    fun e => nine_left C.nine hc (by omega), shared_le hc.ks k⟩

/-- **(1) at the threefold centre for (5,3)**, from (2) at the fivefold one and 046f. -/
theorem marked_three (C : Cited) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (k : Act (orthGraph x) u v) (s : mul (orthGraph x) u + mul (orthGraph x) v + 6 = numB x)
    (e5 : mul (orthGraph x) u = 5) (e3 : mul (orthGraph x) v = 3) :
    (share (orthGraph x) u v = 1 ∧ share (orthGraph x) v u = 1 ∧ Fintype.card V = 30 ∧ sharedMates (orthGraph x) u = 3) ∧ 2 ≤ (marks x v u).card + share (orthGraph x) u v := by
  have h := hc.ks
  have a1 := nine_left C.nine hc (u := u) (by omega)
  have a2 := shared_le h k
  have a3 := (marks_le h u v).trans (contacts C.plane h h30 k s C.load)
  have b1 := share_le (x := x) u v; have b2 := share_le (x := x) v u
  have pr : share (orthGraph x) u v * share (orthGraph x) v u ≤ 1 := by
    have := Nat.mul_le_mul b1 b2; omega
  have su : share (orthGraph x) u v = 1 := by
    by_contra q
    have : share (orthGraph x) u v = 0 := by omega
    rw [this, zero_mul] at a2; omega
  have sv : share (orthGraph x) v u = 1 := by
    by_contra q
    have : share (orthGraph x) v u = 0 := by omega
    rw [this, mul_zero] at a2; omega
  refine ⟨⟨su, sv, by omega, by omega⟩, ?_⟩
  have k' := act_symm k
  rw [su]
  by_contra q
  have m0 : marks x v u = ∅ := Finset.card_eq_zero.1 (by omega)
  rcases SixUntouched.extra_of hc v with e | ⟨-, e⟩
  · obtain ⟨z, hz⟩ := Finset.card_pos.1 (show 0 < extraDeg (orthGraph x) v from e)
    obtain ⟨-, a, no⟩ := Finset.mem_filter.1 hz
    obtain ⟨t, t1, t2⟩ := SixUntouched.covered_of hc z
    rcases out_cases k' t1 (fun vt => no ⟨t, t1, vt, t2⟩) t2 a with r | ⟨r, -⟩
    · rw [m0] at r; simp at r
    · obtain ⟨y, y1, y2⟩ := share_get sv
      have : z = y := common h k.1.symm r.1 a y2 y1.1
      subst this; exact no y1.2
  · have := shared_le h k'
    rw [m0, Finset.card_empty, su, sv] at this; omega

/-- **Section 2 of the text** for two centres with `r(u) ≥ r(v) ≥ 3` and `T = r(u) + r(v) + 6`. -/
theorem centres (C : Cited) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (k : Act (orthGraph x) u v)
    (s : mul (orthGraph x) u + mul (orthGraph x) v + 6 = numB x) (mu : 2 ≤ (marks x u v).card + share (orthGraph x) v u)
    (mv : 2 ≤ (marks x v u).card + share (orthGraph x) u v) : Centres x u v := by
  have s' : mul (orthGraph x) v + mul (orthGraph x) u + 6 = numB x := by omega
  have c := count_off k
  exact ⟨k, by omega, fun p hp pu pv => plane C.plane hc.ks h30 k s hp pu pv, fun y a b => third_mate C.plane hc.ks h30 k s hc a b,
    fun z => twice C.plane hc.ks h30 k s C.load hc z, half_of C hc h30 k s mu, half_of C hc h30 (act_symm k) s' mv⟩

theorem Centres.symm (S : Centres x u v) : Centres x v u :=
  ⟨act_symm S.act, by rw [← off_symm]; exact S.six, fun p hp pv pu => by rw [← off_symm]; exact S.plane p hp pu pv, fun y a b => (S.third y b a).symm,
    fun z => by rw [← off_symm]; exact S.twice z, S.second, S.first⟩

/-- **Section 3, last remark before the tests**: at twelve bases the centres are the only threefold rays. -/
theorem only_two (C : Cited) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 12) (S : Centres x u v) (eu : mul (orthGraph x) u = 3)
    (ev : mul (orthGraph x) v = 3) : ∀ z, 3 ≤ mul (orthGraph x) z → z = u ∨ z = v := by
  intro z hz
  by_contra n
  push Not at n
  have tw : TwoThreefold.Twelve x := ⟨hc.ks, hc.needed, h30, hT⟩
  have z9 := EightOffFrame.nine hc.ks z
  have e3 : mul (orthGraph x) z = 3 := by omega
  have F : SevenApart30.FourteenInterior := TwoHighStars.fourteen (by norm_num) C.interiors
  have : ∃ t ∈ bases (orthGraph x), z ∈ t ∧ (u ∈ t ∨ v ∈ t) := by
    by_contra q
    have := S.twice z
    have e : ((off x {u, v}).filter fun t => z ∈ t) = (bases (orthGraph x)).filter fun t => z ∈ t := by
      ext t
      rw [Finset.mem_filter, Finset.mem_filter, mem_off]
      exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, fun ut => q ⟨t, a.1, a.2, Or.inl ut⟩, fun vt => q ⟨t, a.1, a.2, Or.inr vt⟩⟩, a.2⟩⟩
    rw [e, ← NineOff.mul_eq] at this; omega
  obtain ⟨t, t1, t2, t3 | t3⟩ := this
  · exact tw.threefold_apart F C.seven C.high e3 eu ((mem_bases.1 t1).1 z t2 u t3 n.1).2
  · exact tw.threefold_apart F C.seven C.high e3 ev ((mem_bases.1 t1).1 z t2 v t3 n.2).2

/-- **The theorem for a ray-critical family and two rays at no right angle.** -/
theorem seven_critical (C : Cited) (R : Runs) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (k : Act (orthGraph x) u v) :
    mul (orthGraph x) u + mul (orthGraph x) v + 7 ≤ numB x := by
  wlog le : mul (orthGraph x) v ≤ mul (orthGraph x) u generalizing u v
  · have := this (act_symm k) (by omega); omega
  have h := hc.ks
  have b := C.pair x h h30 u v k.1.symm
  by_contra n
  have s : mul (orthGraph x) u + mul (orthGraph x) v + 6 = numB x := by unfold numB at *; omega
  have h12 : 12 ≤ numB x := C.twelve x h h30
  have nu := EightOffFrame.nine h u
  have du := C.degree x h u
  have dv := NineOff.degree_ge h u
  have k' := act_symm k
  have b1 := share_le (x := x) u v; have b2 := share_le (x := x) v u
  have small : numB x = 12 → Fintype.card V ≤ 28 := by
    intro e
    by_contra q
    have tw : TwoThreefold.Twelve x := ⟨h, hc.needed, h30, e⟩
    have := Finset.card_le_one.1 (C.single x tw (by omega)) u (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩) v (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
    exact k.1 this.symm
  have cases : (mul (orthGraph x) u = 3 ∧ mul (orthGraph x) v = 3) ∨ (mul (orthGraph x) u = 4 ∧ mul (orthGraph x) v = 4) ∨
      (mul (orthGraph x) u = 5 ∧ mul (orthGraph x) v = 3) ∨ (mul (orthGraph x) u = 5 ∧ mul (orthGraph x) v = 4) ∨
      (mul (orthGraph x) u = 5 ∧ mul (orthGraph x) v = 5) := by
    have : ¬(mul (orthGraph x) u = 4 ∧ mul (orthGraph x) v = 3) := by
      rintro ⟨e1, e2⟩
      have := C.three x ⟨h, hc.needed, h30, by unfold numB at s; omega⟩ u
      omega
    omega
  have all : ∀ {u v : V} (S : Centres x u v) (e : mul (orthGraph x) u + mul (orthGraph x) v + 6 = numB x), numB x = 12 → Fintype.card V ≤ 28 ∧
      ∀ z, 3 ≤ mul (orthGraph x) z → z = u ∨ z = v := fun {u v} S e hT => by
    have i := EightOffFrame.nine h u; have j := EightOffFrame.nine h v
    exact ⟨small hT, only_two C hc h30 hT S (by omega) (by omega)⟩
  -- the two centres can be exchanged
  have go : ∀ {p q a b}, Run p q a b → ∀ S : Centres x u v, ¬(mul (orthGraph x) u = p ∧ mul (orthGraph x) v = q ∧ share (orthGraph x) u v = a ∧ share (orthGraph x) v u = b) :=
    fun H S ⟨c1, c2, c3, c4⟩ => H x hc h30 (by omega) u v S c1 c2 c3 c4 (all S s)
  have og : ∀ {p q a b}, Run p q a b → ∀ S : Centres x u v, ¬(mul (orthGraph x) v = p ∧ mul (orthGraph x) u = q ∧ share (orthGraph x) v u = a ∧ share (orthGraph x) u v = b) :=
    fun H S ⟨c1, c2, c3, c4⟩ => H x hc h30 (by omega) v u S.symm c1 c2 c3 c4 (all S.symm (by omega))
  have sh : (share (orthGraph x) u v = 0 ∨ share (orthGraph x) u v = 1) ∧ (share (orthGraph x) v u = 0 ∨ share (orthGraph x) v u = 1) := by omega
  rcases cases with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
  · have := small (by omega)
    have S := centres C hc h30 k s (marked_of C.one hc k (by omega)) (marked_of C.one hc k' (by omega))
    obtain ⟨d1 | d1, d2 | d2⟩ := sh
    exacts [go R.r3300 S ⟨c1, c2, d1, d2⟩, og R.r3310 S ⟨c2, c1, d2, d1⟩, go R.r3310 S ⟨c1, c2, d1, d2⟩, go R.r3311 S ⟨c1, c2, d1, d2⟩]
  · have S := centres C hc h30 k s (marked_of C.one hc k (by omega)) (marked_of C.one hc k' (by omega))
    obtain ⟨d1 | d1, d2 | d2⟩ := sh
    exacts [go R.r4400 S ⟨c1, c2, d1, d2⟩, og R.r4410 S ⟨c2, c1, d2, d1⟩, go R.r4410 S ⟨c1, c2, d1, d2⟩, go R.r4411 S ⟨c1, c2, d1, d2⟩]
  · obtain ⟨⟨d1, d2, -, -⟩, m⟩ := marked_three C hc h30 k s c1 c2
    have S := centres C hc h30 k s (marked_of C.one hc k (by omega)) m
    exact go R.r5311 S ⟨c1, c2, d1, d2⟩
  · have S := centres C hc h30 k s (marked_of C.one hc k (by omega)) (marked_of C.one hc k' (by omega))
    obtain ⟨d1 | d1, d2 | d2⟩ := sh
    exacts [go R.r5400 S ⟨c1, c2, d1, d2⟩, go R.r5401 S ⟨c1, c2, d1, d2⟩, go R.r5410 S ⟨c1, c2, d1, d2⟩, go R.r5411 S ⟨c1, c2, d1, d2⟩]
  · have S := centres C hc h30 k s (marked_of C.one hc k (by omega)) (marked_of C.one hc k' (by omega))
    obtain ⟨d1 | d1, d2 | d2⟩ := sh
    exacts [go R.r5500 S ⟨c1, c2, d1, d2⟩, og R.r5510 S ⟨c2, c1, d2, d1⟩, go R.r5510 S ⟨c1, c2, d1, d2⟩, go R.r5511 S ⟨c1, c2, d1, d2⟩]

/-- The theorem for a critical family in which each of the two rays may be absent: `A`, `B` hold for at most one ray each. -/
theorem seven_part (C : Cited) (R : Runs) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (A B : V → Prop) (uA : ∀ a b, A a → A b → a = b) (uB : ∀ a b, B a → B b → a = b)
    (k : ∀ a b, A a → B b → Act (orthGraph x) a b) : 7 ≤ ((bases (orthGraph x)).filter fun t => (∀ q ∈ t, ¬A q) ∧ ∀ q ∈ t, ¬B q).card := by
  have h12 : 12 ≤ numB x := C.twelve x hc.ks h30
  by_cases hA : ∃ a, A a <;> by_cases hB : ∃ b, B b
  · obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
    have e1 := seven_critical C R hc h30 (k a b ha hb)
    have d := count_off (k a b ha hb)
    refine le_trans (show 7 ≤ (off x {a, b}).card by omega) (Finset.card_le_card fun t ht => ?_)
    obtain ⟨t1, t2, t3⟩ := mem_off.1 ht
    exact Finset.mem_filter.2 ⟨t1, fun q hq e => t2 (uA q a e ha ▸ hq), fun q hq e => t3 (uB q b e hb ▸ hq)⟩
  · obtain ⟨a, ha⟩ := hA
    have b := NineOff.count_one (x := x) a; have d := EightOffFrame.nine hc.ks a
    refine le_trans (show 7 ≤ ((bases (orthGraph x)).filter fun t => a ∉ t).card by omega) (Finset.card_le_card fun t ht => ?_)
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨t1, fun q hq e => t2 (uA q a e ha ▸ hq), fun q _ e => hB ⟨q, e⟩⟩
  · obtain ⟨a, ha⟩ := hB
    have b := NineOff.count_one (x := x) a; have d := EightOffFrame.nine hc.ks a
    refine le_trans (show 7 ≤ ((bases (orthGraph x)).filter fun t => a ∉ t).card by omega) (Finset.card_le_card fun t ht => ?_)
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨t1, fun q _ e => hA ⟨q, e⟩, fun q hq e => t2 (uB q a e ha ▸ hq)⟩
  · refine le_trans (show 7 ≤ (bases (orthGraph x)).card by unfold numB at h12; omega) (Finset.card_le_card fun t ht => ?_)
    exact Finset.mem_filter.2 ⟨ht, fun q _ e => hA ⟨q, e⟩, fun q _ e => hB ⟨q, e⟩⟩

/-- The bases of a part with a property, lifted. -/
theorem part_filter_le (h : IsKS x) (P : V → Prop) [F : Fintype {z // P z}] (Q : Finset {z // P z} → Prop) (Q' : Finset V → Prop)
    (q : ∀ s, Q s → Q' (SixUntouched.lift s)) : ((bases (orthGraph fun z : {z // P z} => x z)).filter Q).card ≤ ((bases (orthGraph x)).filter Q').card := by
  obtain rfl : F = Subtype.fintype P := Subsingleton.elim _ _
  rw [← Finset.card_map (Finset.mapEmbedding (Function.Embedding.subtype P)).toEmbedding]
  refine Finset.card_le_card fun t ht => ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
  obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
  rw [(SixUntouched.part_rays (EightOffFrame.rays h) P).2] at s1
  exact Finset.mem_filter.2 ⟨SixUntouched.lift_bases.1 s1, q s s2⟩

/-- **At least seven bases miss two rays at no right angle**: the count of the whole family is at least that of a critical part, where a ray may be absent. -/
theorem seven_off (C : Cited) (R : Runs) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (k : Act (orthGraph x) u v) : 7 ≤ (off x {u, v}).card := by
  obtain ⟨S, hS⟩ := TwoRings.exists_critical_sub h
  have c : Fintype.card {z // z ∈ S} ≤ 30 := (Fintype.card_subtype_le _).trans h30
  have b := seven_part C R hS c (fun q => q.1 = u) (fun q => q.1 = v) (fun a b e f => Subtype.ext (e.trans f.symm)) (fun a b e f => Subtype.ext (e.trans f.symm))
    (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ (rfl : a = u) (rfl : b = v)
      exact ⟨fun e => k.1 (congrArg Subtype.val e), fun e => k.2 ⟨fun q => e.1 (Subtype.ext q), e.2⟩⟩)
  refine b.trans ?_
  rw [EightOffFrame.off_pair]
  have q := part_filter_le h (fun z => z ∈ S) (fun t => (∀ q ∈ t, ¬q.1 = u) ∧ ∀ q ∈ t, ¬q.1 = v) (fun t => u ∉ t ∧ v ∉ t) fun s hs => ⟨fun hu => by
      obtain ⟨q, q2⟩ := SixUntouched.mem_lift.1 hu; exact hs.1 _ q2 rfl, fun hv => by
      obtain ⟨q, q2⟩ := SixUntouched.mem_lift.1 hv; exact hs.2 _ q2 rfl⟩
  convert q

/-- **057zj for two rays at a right angle**: `r(u) + r(v) ≤ T - 7`. -/
theorem right_angle (H : NineOff.EightOff) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (a : (orthGraph x).Adj u v) :
    mul (orthGraph x) u + mul (orthGraph x) v + 7 ≤ numB x := by
  rcases NineOff.extra_or_base a with a | ⟨z, hz, uw, uz, wz⟩
  · have := NineOff.eight_extra H h h30 a
    have := NineOff.count_extra a
    omega
  · have b := NineOff.eight_base H h h30 hz
    have d := NineOff.count_base h hz
    rw [EightOffFrame.sum_three uw uz wz] at d
    have : 1 ≤ mul (orthGraph x) z := by rw [NineOff.mul_eq]; exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hz, by simp⟩⟩
    omega

/-- **The theorem of 057zk**, in the form in which other libraries assume it. -/
theorem twoRays (C : Cited) (R : Runs) : NineOff.TwoRays := by
  intro V _ x h h30 v w n
  by_cases a : (orthGraph x).Adj v w
  · exact right_angle C.eight h h30 a
  · have k : Act (orthGraph x) v w := ⟨n.symm, a⟩
    have := seven_off C R h h30 k
    have := count_off k
    omega

/-- The same statement as `ExternalSeven.AnyTwo` has it. -/
theorem anyTwo (C : Cited) (R : Runs) : ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ u v, u ≠ v →
    ((QuadrantSwitches.allBases x).filter fun t => u ∈ t).card + ((QuadrantSwitches.allBases x).filter fun t => v ∈ t).card + 7 ≤ (QuadrantSwitches.allBases x).card := by
  intro V _ x h h30 u v n
  have := twoRays C R x h h30 u v n
  rw [NineOff.mul_eq, NineOff.mul_eq] at this
  exact this

/-- Section 6, first sentence: if `X` is in `T - 9` bases, every other ray is in at most two. -/
theorem others_two (C : Cited) (R : Runs) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {X : V} (e : mul (orthGraph x) X + 9 = numB x) :
    ∀ v, v ≠ X → mul (orthGraph x) v ≤ 2 := fun v n => by
  have := twoRays C R x h h30 X v n.symm; omega

end LargePairs
