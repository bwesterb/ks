import ModularRank.Planes
import EvenBases.High

/-!
# Missing normals (057zzaw, section 1, and the count of section 3)

`exists_normal_ray`: two perpendicular pairs in one plane, at least three of the four rays in three bases, at most 31 rays: the normal of the plane is one of the rays.
`Crossed.false`: two planes through `y` with four rays, both normals missing: impossible.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays NoSquare third)

namespace ModularRank

open EvenBases

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-- The vectors at right angles to two different lines are the multiples of one normal. -/
theorem on_normal {p q n z : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hn : ‖n‖ = 1) (pq : ⟪p, q⟫_ℝ ^ 2 ≠ 1) (np : ⟪n, p⟫_ℝ = 0) (nq : ⟪n, q⟫_ℝ = 0) (zp : ⟪z, p⟫_ℝ = 0) (zq : ⟪z, q⟫_ℝ = 0) :
    z = ⟪z, n⟫_ℝ • n := by
  obtain ⟨f, F⟩ := exists_frame hn hp np
  have e := F.inner z q
  have s := frame_sq F q hq
  rw [real_inner_comm] at nq
  rw [zq, zp, nq, mul_zero, zero_mul, zero_add, zero_add] at e
  rw [nq, real_inner_comm] at s
  have qf : ⟪q, f⟫_ℝ ≠ 0 := fun k => pq (by rw [k] at s; linarith)
  have zf := (mul_eq_zero.1 e.symm).resolve_right qf
  have r := F.repr z
  rwa [zp, zf, zero_smul, zero_smul, add_zero, add_zero] at r

section
variable (h : Unit x T)
include h

theorem sq_ne {v w : V} (vw : v ≠ w) : ⟪x v, x w⟫_ℝ ^ 2 ≠ 1 := fun k => h.lines v w vw _ (line_of (h.one v) (h.one w) k)

omit h in
theorem symm0 {v w : V} (a : (orthGraph x).Adj v w) : ⟪x w, x v⟫_ℝ = 0 := a.symm.2

theorem adj_of0 {v w : V} (k : ⟪x v, x w⟫_ℝ = 0) : (orthGraph x).Adj v w :=
  ⟨fun e => by rw [e, self_one (h.one w)] at k; exact one_ne_zero k, k⟩

/-- A mate and the third ray of the base. -/
theorem third_ray {p m : V} (hm : m ∈ mates T p) : ∃ w ∈ used T, (orthGraph x).Adj p w ∧ (orthGraph x).Adj m w := by
  obtain ⟨t, ht, hp, hm, ne⟩ := mem_mates.1 hm
  have c := (h.base t ht).card_eq
  have : ((t.erase p).erase m).card = 1 := by rw [card_erase_of_mem (mem_erase.2 ⟨ne, hm⟩), card_erase_of_mem hp, c]
  obtain ⟨w, hw⟩ := card_eq_one.1 this
  have hw : w ∈ (t.erase p).erase m := hw ▸ mem_singleton_self w
  rw [mem_erase, mem_erase] at hw
  exact ⟨w, mem_used.2 ⟨t, ht, hw.2.2⟩, h.adj ht hp hw.2.2 hw.2.1.symm, h.adj ht hm hw.2.2 hw.1.symm⟩

/-- A mate of `p` in at least two bases has a base without `p`. -/
theorem further {p m : V} (hm : m ∈ mates T p) (two : 2 ≤ mult T m) : ∃ s ∈ T, m ∈ s ∧ p ∉ s := by
  obtain ⟨t, ht, hp, hm, ne⟩ := mem_mates.1 hm
  by_contra no
  push Not at no
  have : T.filter (fun s => m ∈ s) ⊆ {t} := fun s hs => by
    rw [mem_filter] at hs
    exact mem_singleton.2 (h.eq_of hs.1 ht ne hs.2 (no s hs.1 hs.2) hm hp)
  have := card_le_card this
  rw [card_singleton] at this
  exact absurd (two.trans this) (by norm_num)

omit h in
theorem mate_of {p m : V} {s : Finset V} (hs : s ∈ T) (hp : p ∈ s) (hm : m ∈ s) (ne : m ≠ p) : m ∈ mates T p := mem_mates.2 ⟨s, hs, hp, hm, ne⟩

/-- Two rays of one base are not mates of the same ray outside the base, nor of the two rays of a perpendicular pair. -/
theorem clash {s : Finset V} (hs : s ∈ T) {u u' q q' : V} (hu : u ∈ s) (hu' : u' ∈ s) (ne : u ≠ u') (m : u ∈ mates T q) (m' : u' ∈ mates T q') (qs : q ∉ s) (q's : q' ∉ s)
    (k : q = q' ∨ (orthGraph x).Adj q q') : False := by
  rcases k with rfl | k
  · exact qs (third h.sq (h.base s hs) hu hu' ne (h.adj_mate m).symm (h.adj_mate m').symm)
  · have := h.sq q u' q' u (fun e => qs (e ▸ hu')) k (h.adj_mate m').symm (h.adj_mate m) (h.adj hs hu' hu ne.symm)
    exact q's (this ▸ hu)

/-- The other two rays of a base. -/
theorem others {s : Finset V} (hs : s ∈ T) {m : V} (hm : m ∈ s) : ∃ w w', w ∈ s ∧ w' ∈ s ∧ m ≠ w ∧ m ≠ w' ∧ w ≠ w' := by
  have : (s.erase m).card = 2 := by rw [card_erase_of_mem hm, (h.base s hs).card_eq]
  obtain ⟨w, w', ne, e⟩ := card_eq_two.1 this
  have h1 : w ∈ s.erase m := e ▸ mem_insert_self _ _
  have h2 : w' ∈ s.erase m := e ▸ mem_insert_of_mem (mem_singleton_self _)
  rw [mem_erase] at h1 h2
  exact ⟨w, w', h1.2, h2.2, h1.1.symm, h2.1.symm, ne⟩

/-- **057zzaw, section 1.** -/
theorem exists_normal_ray (lo : ∀ v ∈ used T, 2 ≤ mult T v) (n31 : (used T).card ≤ 31) {a a' b b' : V} (aa : (orthGraph x).Adj a a') (bb : (orthGraph x).Adj b b')
    (ab : a ≠ b) (ab' : a ≠ b') (a'b : a' ≠ b) (a'b' : a' ≠ b') (hS : ∀ p ∈ ({a, a', b, b'} : Finset V), p ∈ used T) (high : 11 ≤ mult T a + mult T a' + mult T b + mult T b')
    {n : E} (hn : ‖n‖ = 1) (flat : ∀ p ∈ ({a, a', b, b'} : Finset V), ⟪n, x p⟫_ℝ = 0) :
    ∃ z ∈ used T, ∀ p ∈ ({a, a', b, b'} : Finset V), (orthGraph x).Adj p z := by
  by_contra no
  set S : Finset V := {a, a', b, b'} with S_def
  have miss : ∀ z ∈ used T, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (orthGraph x).Adj p z → (orthGraph x).Adj q z → False := fun z hz p hp q hq pq pz qz => by
    refine no ⟨z, hz, fun r hr => (adj_of0 h ?_).symm⟩
    rw [on_normal (h.one p) (h.one q) hn (sq_ne h pq) (flat p hp) (flat q hq) (symm0 pz) (symm0 qz), real_inner_smul_left, flat r hr, mul_zero]
  have pair : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, (p = q ∨ (orthGraph x).Adj p q) ∨ (p = r ∨ (orthGraph x).Adj p r) ∨ (q = r ∨ (orthGraph x).Adj q r) := by
    have aa' := aa.symm; have bb' := bb.symm
    intro p hp q hq r hr
    simp only [S_def, mem_insert, mem_singleton] at hp hq hr
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl <;> simp [aa, bb, aa', bb']
  have mu : ∀ {p m}, m ∈ mates T p → m ∈ used T := fun hm => used_of_mate hm
  have disj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (mates T p) (mates T q) := fun p hp q hq pq =>
    disjoint_left.2 fun m h1 h2 => miss m (mu h1) p hp q hq pq (h.adj_mate h1) (h.adj_mate h2)
  have out : ∀ p ∈ S, ∀ m ∈ mates T p, m ∉ S := fun p hp m hm k => by
    obtain ⟨w, hw, a1, a2⟩ := third_ray h hm
    exact miss w hw p hp m k (h.adj_mate hm).1 a1 a2
  set M := S.biUnion (mates T) with M_def
  set R := used T \ (S ∪ M) with R_def
  have far : ∀ p ∈ S, ∀ m ∈ mates T p, ∃ w ∈ R, (orthGraph x).Adj m w := by
    intro p hp m hm
    obtain ⟨s, hs, ms, ps⟩ := further h hm (lo m (mu hm))
    have sS : ∀ w ∈ s, w ∉ S := fun w hw k => by
      by_cases e : w = p
      · exact ps (e ▸ hw)
      · have mw : m ≠ w := fun e => out p hp m hm (e ▸ k)
        exact disjoint_left.1 (disj p hp w k (Ne.symm e)) hm (mate_of hs hw ms mw)
    obtain ⟨w, w', hw, hw', e1, e2, e3⟩ := others h hs ms
    by_cases k : w ∈ M
    · by_cases k' : w' ∈ M
      · obtain ⟨q, hq, mq⟩ := mem_biUnion.1 k; obtain ⟨q', hq', mq'⟩ := mem_biUnion.1 k'
        have no' : ∀ q ∈ S, q ∉ s := fun q hq k => sS q k hq
        rcases pair p hp q hq q' hq' with c | c | c
        · exact (clash h hs ms hw e1 hm mq (no' p hp) (no' q hq) c).elim
        · exact (clash h hs ms hw' e2 hm mq' (no' p hp) (no' q' hq') c).elim
        · exact (clash h hs hw hw' e3 mq mq' (no' q hq) (no' q' hq') c).elim
      · exact ⟨w', mem_sdiff.2 ⟨mem_used.2 ⟨s, hs, hw'⟩, fun j => (mem_union.1 j).elim (sS w' hw') k'⟩, h.adj hs ms hw' e2⟩
    · exact ⟨w, mem_sdiff.2 ⟨mem_used.2 ⟨s, hs, hw⟩, fun j => (mem_union.1 j).elim (sS w hw) k⟩, h.adj hs ms hw e1⟩
  have le : ∀ p ∈ S, 2 * mult T p ≤ R.card := fun p hp => by
    rw [← h.card_mates]
    choose! f hf fa using far p hp
    refine card_le_card_of_injOn f hf fun m hm m' hm' e => ?_
    have pf : p ≠ f m := fun k => (mem_sdiff.1 (hf m hm)).2 (mem_union_left _ (k ▸ hp))
    exact h.sq p (f m) m m' pf (h.adj_mate hm) (fa m hm).symm (h.adj_mate hm') (e ▸ (fa m' hm').symm)
  have cM : M.card = ∑ p ∈ S, 2 * mult T p := by
    rw [M_def, card_biUnion fun p hp q hq pq => disj p hp q hq pq]; exact sum_congr rfl fun p _ => h.card_mates p
  have na := aa.1; have nb := bb.1
  have four : ∀ g : V → ℕ, ∑ p ∈ S, g p = g a + g a' + g b + g b' := fun g => by
    rw [S_def, sum_insert (by simp [na, ab, ab']), sum_insert (by simp [a'b, a'b']), sum_insert (by simp [nb]), sum_singleton]; ring
  have cS : S.card = 4 := by rw [card_eq_sum_ones, four]
  have SM : Disjoint S M := disjoint_right.2 fun m hm => by obtain ⟨p, hp, k⟩ := mem_biUnion.1 hm; exact out p hp m k
  have sub : S ∪ M ⊆ used T := union_subset hS fun m hm => by obtain ⟨p, hp, k⟩ := mem_biUnion.1 hm; exact mu k
  have tot := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint SM, cM, four, cS] at tot
  have := le a (by simp [S_def]); have := le a' (by simp [S_def]); have := le b (by simp [S_def]); have := le b' (by simp [S_def])
  change R.card + _ = _ at tot
  omega

end

/-- **Section 3, the remaining case**: `A1 ⟂ A2`, `B1 ⟂ B2`, each pair in a plane with `y`, dots `A · B = (A · y)(B · y)`, and no ray is normal to either plane. -/
structure Crossed (x : V → E) (T : Finset (Finset V)) (A B : Fin 2 → V) (y : V) : Prop where
  a : (orthGraph x).Adj (A 0) (A 1)
  b : (orthGraph x).Adj (B 0) (B 1)
  ay : ∀ i, ⟪x (A i), x y⟫_ℝ ≠ 0
  byy : ∀ i, ⟪x (B i), x y⟫_ℝ ≠ 0
  ney : ∀ i, A i ≠ y
  ney' : ∀ i, B i ≠ y
  ab : ∀ i j, A i ≠ B j
  dot : ∀ i j, ⟪x (A i), x (B j)⟫_ℝ = ⟪x (A i), x y⟫_ℝ * ⟪x (B j), x y⟫_ℝ
  missA : ∀ w ∈ used T, ¬((orthGraph x).Adj (A 0) w ∧ (orthGraph x).Adj (A 1) w)
  missB : ∀ w ∈ used T, ¬((orthGraph x).Adj (B 0) w ∧ (orthGraph x).Adj (B 1) w)
  missAy : ∀ w ∈ used T, ∀ i, ¬((orthGraph x).Adj (A i) w ∧ (orthGraph x).Adj y w)
  missBy : ∀ w ∈ used T, ∀ i, ¬((orthGraph x).Adj (B i) w ∧ (orthGraph x).Adj y w)
  highA : ∀ i, 3 ≤ mult T (A i)
  highB : ∀ i, 3 ≤ mult T (B i)
  highy : 3 ≤ mult T y

namespace Crossed

variable {A B : Fin 2 → V} {y : V}

/-- The vector identities at the end of section 3. -/
theorem numbers (h : Unit x T) (c : Crossed x T A B y) {u p : V} (Au : (orthGraph x).Adj (A 0) u) (Bu : (orthGraph x).Adj (B 0) u) (Ap : (orthGraph x).Adj (A 0) p) (up : (orthGraph x).Adj u p) :
    (∀ j, ⟪x (B j), x p⟫_ℝ ≠ 0) ∧ ⟪x y, x p⟫_ℝ ≠ 0 ∧ ∀ j, ⟪x y, x (B j)⟫_ℝ * ⟪x p, x p⟫_ℝ - ⟪x y, x p⟫_ℝ * ⟪x (B j), x p⟫_ℝ ≠ 0 := by
  have F : IsFrame (x (A 0)) (x u) (x p) := ⟨h.one _, h.one _, h.one _, Au.2, Ap.2, up.2⟩
  have e1 := F.inner (x (B 0)) (x (B 0)); have e2 := F.inner (x (B 0)) (x (B 1)); have e3 := F.inner (x (B 0)) (x y)
  have d0 := c.dot 0 0; have d1 := c.dot 0 1
  have a0 := c.ay 0; have b0 := c.byy 0; have b1 := c.byy 1
  have la := sq_ne h (c.ney 0)
  have l1 : ⟪x (A 0), x y⟫_ℝ ^ 2 ≤ 1 := by
    obtain ⟨n, hn, k⟩ := exists_normal (x (A 0)) 0
    obtain ⟨f, G⟩ := exists_frame (h.one (A 0)) hn (by rw [real_inner_comm]; exact k.1)
    have := frame_sq G (x y) (h.one y)
    rw [real_inner_comm] at this
    nlinarith [sq_nonneg ⟪x y, n⟫_ℝ, sq_nonneg ⟪x y, f⟫_ℝ]
  have s : 0 < 1 - ⟪x (A 0), x y⟫_ℝ ^ 2 := lt_of_le_of_ne (by linarith) fun k => la (by linarith)
  rw [self_one (h.one _), Bu.2, real_inner_comm, d0] at e1
  rw [c.b.2, Bu.2, real_inner_comm (x (A 0)) (x (B 0)), real_inner_comm (x (A 0)) (x (B 1)), d0, d1] at e2
  rw [Bu.2, real_inner_comm (x (A 0)) (x (B 0)), real_inner_comm (x (A 0)) (x y), d0] at e3
  rw [self_one (h.one p)]
  simp only [real_inner_comm (x (B _)) (x y)]
  generalize ⟪x (A 0), x y⟫_ℝ = a at *
  have key : ∀ j, (⟪x (B j), x p⟫_ℝ ≠ 0 ∧ ⟪x (B j), x y⟫_ℝ * 1 - ⟪x y, x p⟫_ℝ * ⟪x (B j), x p⟫_ℝ ≠ 0) ∧ ⟪x y, x p⟫_ℝ ≠ 0 := by
    generalize hb : ⟪x (B 0), x y⟫_ℝ = b at *; generalize hb' : ⟪x (B 1), x y⟫_ℝ = b' at *
    generalize hβ : ⟪x (B 0), x p⟫_ℝ = β at *; generalize hγ : ⟪x (B 1), x p⟫_ℝ = γ at *; generalize ⟪x y, x p⟫_ℝ = η at *
    have a2 : 0 < a ^ 2 := by positivity
    have b2 : 0 < b ^ 2 := by positivity
    have E3 : β * η = b * (1 - a ^ 2) := by linarith
    have E2 : β * γ = -(a ^ 2 * b * b') := by linarith
    have r3 : β * η ≠ 0 := by rw [E3]; exact mul_ne_zero b0 s.ne'
    have r2 : β * γ ≠ 0 := by rw [E2]; exact neg_ne_zero.2 (by positivity)
    have β0 : β ≠ 0 := left_ne_zero_of_mul r3
    have β2 : 0 < β ^ 2 := by positivity
    intro j
    refine ⟨?_, right_ne_zero_of_mul r3⟩
    fin_cases j
    · refine ⟨by simpa [hβ] using β0, fun k => ?_⟩
      have k : b * 1 - η * β = 0 := by simpa [hβ, hb] using k
      have : b * a ^ 2 = 0 := by linarith
      exact mul_ne_zero b0 a2.ne' this
    · refine ⟨by simpa [hγ] using right_ne_zero_of_mul r2, fun k => ?_⟩
      have k : b' * 1 - η * γ = 0 := by simpa [hγ, hb'] using k
      have : b' * (β ^ 2 + b ^ 2 * (1 - a ^ 2) * a ^ 2) = 0 := by
        have : β ^ 2 * (b' * 1 - η * γ) = b' * β ^ 2 - (β * η) * (β * γ) := by ring
        rw [k, E3, E2] at this; linarith
      exact mul_ne_zero b1 (by positivity) this
  exact ⟨fun j => (key j).1.1, (key 0).2, fun j => (key j).1.2⟩

/-- **Both normals missing: impossible through 31 rays.** -/
theorem false (h : Unit x T) (c : Crossed x T A B y) (lo : ∀ v ∈ used T, 2 ≤ mult T v) (n31 : (used T).card ≤ 31) : False := by
  have mu : ∀ {p m}, m ∈ mates T p → m ∈ used T := fun hm => used_of_mate hm
  have usd : ∀ {v}, 3 ≤ mult T v → v ∈ used T := fun k => mult_pos.2 (by omega)
  have nadj : ∀ {v w : V}, ⟪x v, x w⟫_ℝ ≠ 0 → w ∉ mates T v := fun k m => k (h.adj_mate m).2
  have nadj' : ∀ {v w : V}, ⟪x v, x w⟫_ℝ ≠ 0 → v ∉ mates T w := fun k m => k (h.adj_mate m).symm.2
  set MA := mates T (A 0) ∪ mates T (A 1) with MA_def
  set MB := mates T (B 0) ∪ mates T (B 1) with MB_def
  have dA : Disjoint (mates T (A 0)) (mates T (A 1)) := disjoint_left.2 fun m k k' => c.missA m (mu k) ⟨h.adj_mate k, h.adj_mate k'⟩
  have dB : Disjoint (mates T (B 0)) (mates T (B 1)) := disjoint_left.2 fun m k k' => c.missB m (mu k) ⟨h.adj_mate k, h.adj_mate k'⟩
  have dy : Disjoint (MA ∪ MB) (mates T y) := disjoint_left.2 fun m k k' => by
    rcases mem_union.1 k with k | k <;> rcases mem_union.1 k with k | k
    · exact c.missAy m (mu k) 0 ⟨h.adj_mate k, h.adj_mate k'⟩
    · exact c.missAy m (mu k) 1 ⟨h.adj_mate k, h.adj_mate k'⟩
    · exact c.missBy m (mu k) 0 ⟨h.adj_mate k, h.adj_mate k'⟩
    · exact c.missBy m (mu k) 1 ⟨h.adj_mate k, h.adj_mate k'⟩
  have inter : ∀ i j, (mates T (A i) ∩ mates T (B j)).card ≤ 1 := fun i j => card_le_one.2 fun m k m' k' => by
    rw [mem_inter] at k k'
    exact h.sq (A i) (B j) m m' (c.ab i j) (h.adj_mate k.1) (h.adj_mate k.2) (h.adj_mate k'.1) (h.adj_mate k'.2)
  have split : MA ∩ MB = ((mates T (A 0) ∩ mates T (B 0)) ∪ (mates T (A 0) ∩ mates T (B 1))) ∪ ((mates T (A 1) ∩ mates T (B 0)) ∪ (mates T (A 1) ∩ mates T (B 1))) := by
    rw [MA_def, MB_def, union_inter_distrib_right, inter_union_distrib_left, inter_union_distrib_left]
  have i00 := inter 0 0; have i01 := inter 0 1; have i10 := inter 1 0; have i11 := inter 1 1
  have ci : (MA ∩ MB).card ≤ (mates T (A 0) ∩ mates T (B 0)).card + 3 := by
    rw [split]
    have u1 := card_union_le ((mates T (A 0) ∩ mates T (B 0)) ∪ (mates T (A 0) ∩ mates T (B 1))) ((mates T (A 1) ∩ mates T (B 0)) ∪ (mates T (A 1) ∩ mates T (B 1)))
    have u2 := card_union_le (mates T (A 0) ∩ mates T (B 0)) (mates T (A 0) ∩ mates T (B 1)); have u3 := card_union_le (mates T (A 1) ∩ mates T (B 0)) (mates T (A 1) ∩ mates T (B 1))
    omega
  set S : Finset V := {A 0, A 1, B 0, B 1, y} with S_def
  have a01 := c.a.1; have b01 := c.b.1
  have cS : S.card = 5 := by
    rw [S_def, card_insert_of_notMem (by simp [a01, c.ab, c.ney]), card_insert_of_notMem (by simp [c.ab, c.ney]), card_insert_of_notMem (by simp [b01, c.ney']), card_insert_of_notMem (by simp [c.ney']), card_singleton]
  set U := (MA ∪ MB) ∪ mates T y with U_def
  -- none of the five is a mate of one of the five
  have dot0 : ∀ i j, ⟪x (A i), x (B j)⟫_ℝ ≠ 0 := fun i j => by rw [c.dot]; exact mul_ne_zero (c.ay i) (c.byy j)
  have mA : ∀ i j, A i ∉ mates T (A j) := fun i j k => by
    obtain ⟨w, hw, a1, a2⟩ := third_ray h k
    have ne := (h.adj_mate k).1
    fin_cases i <;> fin_cases j
    · exact ne rfl
    · exact c.missA w hw ⟨a2, a1⟩
    · exact c.missA w hw ⟨a1, a2⟩
    · exact ne rfl
  have mB : ∀ i j, B i ∉ mates T (B j) := fun i j k => by
    obtain ⟨w, hw, a1, a2⟩ := third_ray h k
    have ne := (h.adj_mate k).1
    fin_cases i <;> fin_cases j
    · exact ne rfl
    · exact c.missB w hw ⟨a2, a1⟩
    · exact c.missB w hw ⟨a1, a2⟩
    · exact ne rfl
  have yy : y ∉ mates T y := fun k => (h.adj_mate k).1 rfl
  have SU : Disjoint S U := disjoint_left.2 fun m hm k => by
    simp only [U_def, MA_def, MB_def, mem_union] at k
    simp only [S_def, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · rcases k with ((k | k) | k | k) | k
      · exact mA 0 0 k
      · exact mA 0 1 k
      · exact nadj' (dot0 0 0) k
      · exact nadj' (dot0 0 1) k
      · exact nadj' (c.ay 0) k
    · rcases k with ((k | k) | k | k) | k
      · exact mA 1 0 k
      · exact mA 1 1 k
      · exact nadj' (dot0 1 0) k
      · exact nadj' (dot0 1 1) k
      · exact nadj' (c.ay 1) k
    · rcases k with ((k | k) | k | k) | k
      · exact nadj (dot0 0 0) k
      · exact nadj (dot0 1 0) k
      · exact mB 0 0 k
      · exact mB 0 1 k
      · exact nadj' (c.byy 0) k
    · rcases k with ((k | k) | k | k) | k
      · exact nadj (dot0 0 1) k
      · exact nadj (dot0 1 1) k
      · exact mB 1 0 k
      · exact mB 1 1 k
      · exact nadj' (c.byy 1) k
    · rcases k with ((k | k) | k | k) | k
      · exact nadj (c.ay 0) k
      · exact nadj (c.ay 1) k
      · exact nadj (c.byy 0) k
      · exact nadj (c.byy 1) k
      · exact yy k
  have sub : S ∪ U ⊆ used T := union_subset (fun m hm => by
      simp only [S_def, mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact usd (c.highA 0)
      · exact usd (c.highA 1)
      · exact usd (c.highB 0)
      · exact usd (c.highB 1)
      · exact usd c.highy) fun m k => by
    simp only [U_def, MA_def, MB_def, mem_union] at k
    rcases k with ((k | k) | k | k) | k <;> exact mu k
  have cU := card_union_of_disjoint dy
  have cAB := card_union_add_card_inter MA MB
  have cA := card_union_of_disjoint dA; have cB := card_union_of_disjoint dB
  rw [h.card_mates, h.card_mates] at cA cB; rw [h.card_mates] at cU
  have tot := card_le_card sub
  rw [card_union_of_disjoint SU, cS] at tot
  have hA0 := c.highA 0; have hA1 := c.highA 1; have hB0 := c.highB 0; have hB1 := c.highB 1; have hy := c.highy
  change U.card = _ at cU; change MA.card = _ at cA; change MB.card = _ at cB
  have all : S ∪ U = used T := eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint SU, cS]; omega)
  obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < (mates T (A 0) ∩ mates T (B 0)).card)
  rw [mem_inter] at hu
  -- the third ray of the base through `A` and `u`
  obtain ⟨t, ht, At, ut, uA⟩ := mem_mates.1 hu.1
  obtain ⟨p, pt, pA, pu⟩ : ∃ p ∈ t, p ≠ A 0 ∧ p ≠ u := by
    obtain ⟨w, w', hw, hw', e1, e2, e3⟩ := others h ht At
    by_cases k : w = u
    · exact ⟨w', hw', e2.symm, fun k' => e3 (k.trans k'.symm)⟩
    · exact ⟨w, hw, e1.symm, k⟩
  have pm : p ∈ mates T (A 0) := mate_of ht At pt pA
  obtain ⟨n1, n2, n3⟩ := c.numbers h (h.adj_mate hu.1) (h.adj_mate hu.2) (h.adj_mate pm) (h.adj ht ut pt pu.symm)
  obtain ⟨s, hs, ps, As⟩ := further h pm (lo p (mu pm))
  have pS : p ∉ S := fun k => disjoint_left.1 SU k (mem_union_left _ (mem_union_left _ (mem_union_left _ pm)))
  have sS : ∀ w ∈ s, w ∉ S := fun w hw k => by
    have pw : p ≠ w := fun e => pS (e ▸ k)
    have a := h.adj hs hw ps pw.symm
    simp only [S_def, mem_insert, mem_singleton] at k
    rcases k with rfl | rfl | rfl | rfl | rfl
    · exact As hw
    · exact c.missA p (mu pm) ⟨h.adj_mate pm, a⟩
    · exact n1 0 a.2
    · exact n1 1 a.2
    · exact n2 a.2
  have nA : ∀ i, A i ∉ s := fun i k => sS _ k (by fin_cases i <;> simp [S_def])
  have nB : ∀ i, B i ∉ s := fun i k => sS _ k (by fin_cases i <;> simp [S_def])
  have ny : y ∉ s := fun k => sS _ k (by simp [S_def])
  obtain ⟨q, q', hq, hq', e1, e2, e3⟩ := others h hs ps
  have kind : ∀ w ∈ s, p ≠ w → (∃ j, w ∈ mates T (B j)) ∨ w ∈ mates T y := fun w hw pw => by
    have := (mem_union.1 (all ▸ mem_used.2 ⟨s, hs, hw⟩ : w ∈ S ∪ U)).resolve_left (sS w hw)
    simp only [U_def, MA_def, MB_def, mem_union] at this
    rcases this with ((k | k) | k | k) | k
    · exact (clash h hs ps hw pw pm k (nA 0) (nA 0) (Or.inl rfl)).elim
    · exact (clash h hs ps hw pw pm k (nA 0) (nA 1) (Or.inr c.a)).elim
    · exact Or.inl ⟨0, k⟩
    · exact Or.inl ⟨1, k⟩
    · exact Or.inr k
  have fin : ∀ w w', w ∈ s → w' ∈ s → p ≠ w → p ≠ w' → w ≠ w' → w ∈ mates T y → ∀ j, w' ∈ mates T (B j) → False := fun w w' hw hw' a1 a2 a3 k j k' =>
    n3 j (quadric (h.ne_zero p) (h.ne_zero w) (h.ne_zero w') (h.adj hs ps hw a1).2 (h.adj hs ps hw' a2).2 (h.adj hs hw hw' a3).2 (h.adj_mate k).2 (h.adj_mate k').2)
  have BB : ∀ i j, B i = B j ∨ (orthGraph x).Adj (B i) (B j) := fun i j => by
    fin_cases i <;> fin_cases j
    · exact Or.inl rfl
    · exact Or.inr c.b
    · exact Or.inr c.b.symm
    · exact Or.inl rfl
  rcases kind q hq e1 with ⟨j, k⟩ | k <;> rcases kind q' hq' e2 with ⟨j', k'⟩ | k'
  · exact clash h hs hq hq' e3 k k' (nB j) (nB j') (BB j j')
  · exact fin q' q hq' hq e2 e1 e3.symm k' j k
  · exact fin q q' hq hq' e1 e2 e3 k j' k'
  · exact clash h hs hq hq' e3 k k' ny ny (Or.inl rfl)

end Crossed
end ModularRank
