import AnyDeletion.Many

/-!
# One missed base: three inside pairs, and at least four rays in `T` (064j section 3)
-/

open scoped InnerProductSpace
open TriangleRules CosineField OneFailure SignField

namespace AnyDeletion

variable {V : Type} {x : V → E} {T : Set V} {v : V} {F : Fin 3 → V}

/-- The base with centre `s` and leaves `y`, `z`, all leaves interior for `F` and outside `T`. -/
structure Pair (x : V → E) (T : Set V) (F : Fin 3 → V) (s y z : V) : Prop where
  mem : s ∈ T
  base : Base (orthGraph x) s y z
  left : y ∉ T ∧ Interior (orthGraph x) F y
  right : z ∉ T ∧ Interior (orthGraph x) F z

variable (h : Inside x T v) (o : IsOneFailure (orthGraph x) T F) (e : F 0 = v)

include h o in
/-- A base missed by an independent set `c` that contains an axis: its centre is in `T`; if the centre blocks an axis in `c`, the base is an inside pair. -/
theorem unhit {c : Set V} {i : Fin 3} (hi : F i ∈ c) {a b d : V} (hb : Base (orthGraph x) a b d) (ha : a ∉ c) (hb' : b ∉ c) (hd : d ∉ c) :
    ∃ s y z, s ∈ T ∧ Base (orthGraph x) s y z ∧ s ∉ c ∧ y ∉ c ∧ z ∉ c ∧ ((orthGraph x).Adj (F i) s → Pair x T F s y z) := by
  have m : a ∈ T ∨ b ∈ T ∨ d ∈ T := by
    rcases o.met a b d hb with m | m | m | m
    · exact Or.inl m
    · exact Or.inr (Or.inl m)
    · exact Or.inr (Or.inr m)
    · rcases m i with e | e | e <;> rw [e] at hi <;> contradiction
  obtain ⟨s, y, z, sT, hb, hs, hy, hz, yT, zT⟩ := centre_of o.indep hb ha hb' hd m
  refine ⟨s, y, z, sT, hb, hs, hy, hz, fun k => ?_⟩
  have dj := base_disjoint h.sq o sT k hb (fun e => hy (e ▸ hi)) (fun e => hz (e ▸ hi))
  exact ⟨sT, hb, ⟨yT, interior_left h.sq o k hb dj⟩, zT, interior_left h.sq o k (Base.swap hb) fun j => ⟨(dj j).1, (dj j).2.2, (dj j).2.1⟩⟩

include h o e in
/-- The rays that are lost when an axis is selected are at a right angle to it. -/
theorem lost {c : Set V} {i : Fin 3} (hi : F i ∈ c) (hc : ∀ t ∈ T, ¬(orthGraph x).Adj (F i) t → t ∈ c) : ∀ n, n ∈ T ∨ n = v → n ∉ c → ⟪x n, x (F i)⟫_ℝ = 0 := fun n hn nc => by
  rcases hn with hn | rfl
  · by_contra k
    exact nc (hc n hn fun a => k (by rw [real_inner_comm]; exact a.2))
  · rw [← e] at nc ⊢
    exact (o.base 0 i fun e' => nc (e' ▸ hi)).2

include h o e in
/-- **An inside pair for every axis.** -/
theorem inside_pair (i : Fin 3) : ∃ s y z, (orthGraph x).Adj (F i) s ∧ Pair x T F s y z := by
  let c : Set V := {t | t = F i ∨ t ∈ T ∧ ¬(orthGraph x).Adj (F i) t}
  have hi : F i ∈ c := Or.inl rfl
  obtain ⟨a, b, d, hb, ha, hb', hd⟩ := h.hard c (by
    rintro a (rfl | ⟨ha, na⟩) b (rfl | ⟨hb, nb⟩) k
    exacts [k.ne rfl, nb k, na k.symm, o.indep a ha b hb k]) (x (F i)) (h.rays.ne_zero _) (lost h o e hi fun t ht n => Or.inr ⟨ht, n⟩)
  obtain ⟨s, y, z, sT, hb, hs, -, -, k⟩ := unhit h o hi hb ha hb' hd
  have as : (orthGraph x).Adj (F i) s := by by_contra n; exact hs (Or.inr ⟨sT, n⟩)
  exact ⟨s, y, z, as, k as⟩

/-! ### `T` has at least four rays -/

include h o e in
/-- A single blocker: some pair has both leaves blocked by further rays of `T`. -/
theorem both_blocked_inside {i : Fin 3} {s : V} (hs : ∀ a, a ∈ blockers (orthGraph x) T (F i) ↔ a = s) :
    ∃ y z, Pair x T F s y z ∧ BlockedOff (orthGraph x) T (F i) y ∧ BlockedOff (orthGraph x) T (F i) z := by
  classical
  by_contra hcon
  push Not at hcon
  have sq := h.sq
  have hsS := (hs s).2 rfl
  obtain ⟨p, p0, p1, p2⟩ := exists_perp (x s) (x v)
  -- the free leaves; of two free leaves of one base only one
  let r : V → V → Prop := WellOrderingRel
  let M : Set V := {m | ∃ m', Pair x T F s m m' ∧ ¬BlockedOff (orthGraph x) T (F i) m ∧ (¬BlockedOff (orthGraph x) T (F i) m' → r m m')}
  let c : Set V := {t | t = F i ∨ (t ∈ T ∧ ¬(orthGraph x).Adj (F i) t) ∨ t ∈ M}
  have hi : F i ∈ c := Or.inl rfl
  have MM : ∀ m ∈ M, ∀ l ∈ M, ¬(orthGraph x).Adj m l := by
    rintro m ⟨m', hm, fm, rm⟩ l ⟨l', hl, fl, rl⟩ a
    have e1 : m' = l := apex sq hm.base.1 hm.base.2.1.symm hm.base.2.2.symm hl.base.1.symm a.symm
    have e2 : l' = m := apex sq hl.base.1 hl.base.2.1.symm hl.base.2.2.symm hm.base.1.symm a
    subst e1; subst e2
    exact asymm_of r (rm fl) (rl fm)
  have Ma : ∀ m ∈ M, ¬(orthGraph x).Adj (F i) m := by rintro m ⟨m', hm, -⟩ a; exact (hm.left.2 i).2 a.symm
  have MT : ∀ m ∈ M, ∀ t ∈ T, ¬(orthGraph x).Adj (F i) t → ¬(orthGraph x).Adj m t := by rintro m ⟨m', -, fm, -⟩ t ht nt a; exact fm ⟨t, ht, nt, a⟩
  obtain ⟨a, b, d, hb, ha, hb', hd⟩ := h.hard c (by
    rintro a (rfl | ⟨ha, na⟩ | ha) b (rfl | ⟨hb, nb⟩ | hb) k
    exacts [k.ne rfl, nb k, Ma _ hb k, na k.symm, o.indep a ha b hb k, MT _ hb _ ha na k.symm, Ma _ ha k.symm, MT _ ha _ hb nb k, MM _ ha _ hb k]) p p0 (by
    intro n hn nc
    rcases hn with hn | rfl
    · have : n ∈ blockers (orthGraph x) T (F i) := ⟨hn, by by_contra k; exact nc (Or.inr (Or.inl ⟨hn, k⟩))⟩
      rw [(hs n).1 this, real_inner_comm]; exact p1
    · rw [real_inner_comm]; exact p2)
  obtain ⟨t, y, z, tT, hb, ht, hy, hz, k⟩ := unhit h o hi hb ha hb' hd
  have as : (orthGraph x).Adj (F i) t := by by_contra n; exact ht (Or.inr (Or.inl ⟨tT, n⟩))
  have P := k as
  obtain rfl := (hs t).1 ⟨tT, as⟩
  have P' : Pair x T F t z y := ⟨P.mem, Base.swap P.base, P.right, P.left⟩
  by_cases fy : BlockedOff (orthGraph x) T (F i) y
  · exact hz (Or.inr (Or.inr ⟨y, P', hcon y z P fy, fun n => absurd fy n⟩))
  by_cases fz : BlockedOff (orthGraph x) T (F i) z
  · exact hy (Or.inr (Or.inr ⟨z, P, fy, fun n => absurd fz n⟩))
  rcases trichotomous_of r y z with q | q | q
  · exact hy (Or.inr (Or.inr ⟨z, P, fy, fun _ => q⟩))
  · exact P.base.2.2.ne q
  · exact hz (Or.inr (Or.inr ⟨y, P', fz, fun _ => q⟩))

theorem oblique (hx : BowTies.IsRays x) (hi : ∀ a ∈ T, ∀ b ∈ T, ¬(orthGraph x).Adj a b) {a b : V} (ha : a ∈ T) (hb : b ∈ T) : ⟪x a, x b⟫_ℝ ≠ 0 := fun k => by
  by_cases e : a = b
  · subst e; exact hx.ne_zero a (inner_self_eq_zero.1 k)
  · exact hi a ha b hb ⟨e, k⟩

/-- A base whose two leaves are both blocked by further rays of `T` has a middle.  (`SignField.middle_of_base` for rays that need not be a Kochen-Specker system.) -/
theorem middle_of (hx : BowTies.IsRays x) (hi : ∀ a ∈ T, ∀ b ∈ T, ¬(orthGraph x).Adj a b) {s y z a b : V} (hb : Base (orthGraph x) s y z) (hs : s ∈ T) (ha : a ∈ T) (hb' : b ∈ T)
    (as : a ≠ s) (bs : b ≠ s) (ya : (orthGraph x).Adj y a) (zb : (orthGraph x).Adj z b) : Middle x T s a b := by
  have sq := OneCut.noSquare_orthGraph hx
  have ob := fun {a b} (ha : a ∈ T) (hb : b ∈ T) => oblique hx hi ha hb
  have lt : ∀ {v w : V}, v ≠ w → cosSq (x v) (x w) < 1 := fun {v w} n => lt_of_le_of_ne (cosSq_le_one _ _) fun e => by
    obtain ⟨r, hr⟩ := (cosSq_eq_one (hx.ne_zero v) (hx.ne_zero w)).1 e
    exact hx.not_parallel v w n r hr
  have ab : a ≠ b := by
    rintro rfl
    exact sq a y s z as hb.2.2.ne ya.symm hb.1.symm hb.2.1 zb
  have n := hx.ne_zero
  have ss := (real_inner_self_pos.2 (n s)).ne'
  have e := parseval (n s) (n y) (n z) hb.1.2 hb.2.1.2 hb.2.2.2 (x a) (x b)
  rw [show ⟪x a, x y⟫_ℝ = 0 from ya.symm.2, zb.2, zero_mul, mul_zero, zero_div, zero_div, add_zero, add_zero] at e
  have p : ⟪x a, x b⟫_ℝ * ⟪x s, x s⟫_ℝ = ⟪x a, x s⟫_ℝ * ⟪x s, x b⟫_ℝ := by rw [e]; field_simp
  refine ⟨⟨hs, ha, hb'⟩, ⟨as, bs, ab⟩, p, ?_, ⟨cosSq_pos (ob ha hs), lt as⟩, cosSq_pos (ob hs hb'), lt bs.symm⟩
  have na' := norm_ne_zero_iff.2 (n a); have nb' := norm_ne_zero_iff.2 (n b); have ns := norm_ne_zero_iff.2 (n s)
  rw [real_inner_self_eq_norm_sq] at p
  unfold cosSq
  rw [div_mul_div_comm, ← mul_pow ⟪x a, x s⟫_ℝ, ← p]
  field_simp

include h o e in
/-- Among three blockers of the three axes there is not all of `T`. -/
theorem fourth {u : Fin 3 → V} (hu : ∀ i, u i ∈ blockers (orthGraph x) T (F i)) : ∃ D ∈ T, ∀ i, D ≠ u i := by
  by_contra k
  push Not at k
  have inj : Function.Injective u := fun i j e => by
    by_contra hij
    exact blocker_one h.sq o (hu i).1 hij (hu i).2 (e ▸ (hu j).2)
  have one : ∀ i a, a ∈ blockers (orthGraph x) T (F i) ↔ a = u i := fun i a => by
    refine ⟨fun ha => ?_, fun e => e ▸ hu i⟩
    obtain ⟨j, rfl⟩ := k a ha.1
    by_contra hn
    exact blocker_one h.sq o ha.1 (fun e => hn (by rw [e])) ha.2 (hu j).2
  have mid : ∀ i, ∃ a b, Middle x T (u i) a b := fun i => by
    obtain ⟨y, z, P, ⟨a, ha, na, ya⟩, b, hb, nb, zb⟩ := both_blocked_inside h o e (one i)
    exact ⟨a, b, middle_of h.rays o.indep P.base P.mem ha hb (fun e => na (e ▸ (hu i).2)) (fun e => nb (e ▸ (hu i).2)) ya zb⟩
  obtain ⟨a, b, m⟩ := mid 0
  obtain ⟨a', b', m'⟩ := mid 1
  exact two_inside inj (by decide) m m' ⟨k _ m.mem.2.1, k _ m.mem.2.2, k _ m'.mem.2.1, k _ m'.mem.2.2⟩

/-! ### At least four rays in the three pairs -/

include o in
/-- No triangle of interior rays outside `T`. -/
theorem no_tri {a b c : V} (ha : a ∉ T) (hb : b ∉ T) (hc : c ∉ T) (i : Interior (orthGraph x) F a ∧ Interior (orthGraph x) F b ∧ Interior (orthGraph x) F c) : ¬Base (orthGraph x) a b c := fun k => by
  rcases o.met a b c k with m | m | m | m
  · exact ha m
  · exact hb m
  · exact hc m
  · rcases m 0 with e | e | e
    exacts [(i.1 0).1 e.symm, (i.2.1 0).1 e.symm, (i.2.2 0).1 e.symm]

include h o in
theorem four_leaves [DecidableEq V] {s y z : Fin 3 → V} (inj : Function.Injective s) (P : ∀ i, Pair x T F (s i) (y i) (z i)) {U : Finset V} (hU : ∀ i, y i ∈ U ∧ z i ∈ U) (oU : ∀ w ∈ U, w ∉ T ∧ Interior (orthGraph x) F w) :
    4 ≤ U.card := by
  by_contra c
  let f : Fin 3 → Finset V := fun i => {y i, z i}
  have fi : Function.Injective f := fun i j e => by
    refine inj ?_
    have m1 : y j ∈ f i := by rw [e]; simp [f]
    have m2 : z j ∈ f i := by rw [e]; simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at m1 m2
    have b := (P i).base; have b' := (P j).base
    have ne := b'.2.2.ne
    rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
    · exact absurd (m1.trans m2.symm) ne
    · rw [m1, m2] at b'; exact apex h.sq b.2.2 b.1 b.2.1 b'.1 b'.2.1
    · rw [m1, m2] at b'; exact apex h.sq b.2.2 b.1 b.2.1 b'.2.1 b'.1
    · exact absurd (m1.trans m2.symm) ne
  have sub : Finset.univ.image f ⊆ U.powersetCard 2 := fun t ht => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.mem_powersetCard]
    refine ⟨fun w hw => ?_, Finset.card_pair (P i).base.2.2.ne⟩
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    exacts [(hU i).1, (hU i).2]
  have c1 := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ fi, Finset.card_univ, Fintype.card_fin, Finset.card_powersetCard] at c1
  have c3 : U.card = 3 := by
    have : U.card ≤ 3 := by omega
    interval_cases U.card <;> simp_all
  have all := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injective _ fi, Finset.card_powersetCard, c3]; simp)
  obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := Finset.card_eq_three.1 c3
  have adj : ∀ p q, p ∈ ({a, b, d} : Finset V) → q ∈ ({a, b, d} : Finset V) → p ≠ q → (orthGraph x).Adj p q := fun p q hp hq pq => by
    have : ({p, q} : Finset V) ∈ Finset.univ.image f := by
      rw [all, Finset.mem_powersetCard]
      exact ⟨fun w hw => by simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption, Finset.card_pair pq⟩
    obtain ⟨i, -, k⟩ := Finset.mem_image.1 this
    have m1 : p ∈ f i := by rw [k]; simp
    have m2 : q ∈ f i := by rw [k]; simp
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at m1 m2
    have b := (P i).base.2.2
    rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
    exacts [absurd rfl pq, b, b.symm, absurd rfl pq]
  have ma := oU a (by simp); have mb := oU b (by simp); have md := oU d (by simp)
  exact no_tri o ma.1 mb.1 md.1 ⟨ma.2, mb.2, md.2⟩ ⟨adj a b (by simp) (by simp) ab, adj a d (by simp) (by simp) ad, adj b d (by simp) (by simp) bd⟩

end AnyDeletion
