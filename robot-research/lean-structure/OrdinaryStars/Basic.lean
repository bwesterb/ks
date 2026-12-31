import ThreeStars.Stars

/-!
# Three threefold stars and one twofold star: the numbers of section 1 of 056s

`Stars x h`: a `System` (ray-critical, twelve bases, no two rays in three bases orthogonal) with exactly three rays in three bases
(*high centres*), one ray `h` in two bases (the *ordinary centre*), and all other rays in one base (*private*).
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace OrdinaryStars

open EndPrices
open SharedWinner (basesAt Shared)
open TurnsHarmonic (Com mem_par mate_base mem_mates_of adj_split noSq sum_adj)
open TwoThreefold (load)
open ThreeStars

variable {V : Type} [Fintype V] {x : V → E} {h : V}

local notation "𝔾" => orthGraph x

/-- The high centres: the rays in three bases. -/
noncomputable def hi (x : V → E) : Finset V := {v | numBases (orthGraph x) v = 3}

/-- **Three high centres, one ordinary centre `h`, all other rays private.** -/
structure Stars (x : V → E) (h : V) : Prop extends System x where
  three : (hi x).card = 3
  two : numBases (orthGraph x) h = 2
  rest : ∀ v, v = h ∨ numBases (orthGraph x) v = 1 ∨ numBases (orthGraph x) v = 3

/-- `p(v)`: the number of high centres among the extra neighbours. -/
noncomputable def pp (x : V → E) (v : V) : ℕ := {u ∈ partners (orthGraph x) v | numBases (orthGraph x) u = 3}.card
/-- The number of high centres among the mates; at `h` it is the number `s` of mixed bases. -/
noncomputable def zc (x : V → E) (v : V) : ℕ := {u ∈ mates (orthGraph x) v | numBases (orthGraph x) u = 3}.card
/-- 1 if `h` is an extra neighbour, otherwise 0. -/
noncomputable def oo (x : V → E) (h v : V) : ℕ := if h ∈ partners (orthGraph x) v then 1 else 0
/-- 1 if `h` is a mate, otherwise 0. -/
noncomputable def zh (x : V → E) (h v : V) : ℕ := if h ∈ mates (orthGraph x) v then 1 else 0

theorem mem_hi {v : V} : v ∈ hi x ↔ numBases 𝔾 v = 3 := by simp [hi]

theorem mem_mates {v u : V} : u ∈ mates 𝔾 v ↔ u ≠ v ∧ Com 𝔾 v u :=
  ⟨mate_base, fun ⟨h1, _, h2, h3, h4⟩ => mem_mates_of h2 h3 h4 h1⟩

theorem com_adj {v u : V} (hc : Com 𝔾 v u) (hne : v ≠ u) : (𝔾).Adj v u := by
  obtain ⟨t, h1, h2, h3⟩ := hc; exact adj_of h1 h2 h3 hne

theorem pp_pos {v : V} : 0 < pp x v ↔ ∃ c, Partner 𝔾 v c ∧ numBases 𝔾 c = 3 := by
  unfold pp; rw [Finset.card_pos]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, mem_par.1 (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2⟩,
    fun ⟨c, h1, h2⟩ => ⟨c, Finset.mem_filter.2 ⟨mem_par.2 h1, h2⟩⟩⟩

theorem zc_pos {v : V} : 0 < zc x v ↔ ∃ c, c ≠ v ∧ Com 𝔾 v c ∧ numBases 𝔾 c = 3 := by
  unfold zc; rw [Finset.card_pos]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
    exact ⟨c, (mem_mates.1 h1).1, (mem_mates.1 h1).2, h2⟩
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨c, Finset.mem_filter.2 ⟨mem_mates.2 ⟨h1, h2⟩, h3⟩⟩

theorem oo_one {v : V} : oo x h v = 1 ↔ Partner 𝔾 v h := by unfold oo; rw [← mem_par]; split_ifs with hh <;> simp [hh]
theorem zh_one {v : V} : zh x h v = 1 ↔ h ≠ v ∧ Com 𝔾 v h := by unfold zh; rw [← mem_mates]; split_ifs with hh <;> simp [hh]
theorem oo_le (v : V) : oo x h v ≤ 1 := by unfold oo; split_ifs <;> omega
theorem zh_le (v : V) : zh x h v ≤ 1 := by unfold zh; split_ifs <;> omega

theorem pp_le (v : V) : pp x v ≤ mm 𝔾 v := Finset.card_filter_le _ _

/-- The nonprivate extra neighbours are among all of them. -/
theorem pp_oo_le (h2 : numBases 𝔾 h = 2) (v : V) : pp x v + oo x h v ≤ mm 𝔾 v := by
  unfold oo
  split_ifs with hh
  · have : insert h {u ∈ partners 𝔾 v | numBases 𝔾 u = 3} ⊆ partners 𝔾 v :=
      Finset.insert_subset hh (Finset.filter_subset _ _)
    have := Finset.card_le_card this
    rwa [Finset.card_insert_of_notMem (by simp [h2])] at this
  · exact pp_le v

namespace Stars
variable (S : Stars x h)
include S

theorem h_ne {c : V} (hc : numBases 𝔾 c = 3) : c ≠ h := by rintro rfl; have := S.two; omega
theorem priv_ne {v : V} (hv : numBases 𝔾 v = 1) : v ≠ h := by rintro rfl; have := S.two; omega

theorem num_eq (u : V) : numBases 𝔾 u = 1 + 2 * (if numBases 𝔾 u = 3 then 1 else 0) + if u = h then 1 else 0 := by
  rcases S.rest u with rfl | h1 | h1
  · rw [S.two]; simp
  · simp [h1, S.priv_ne h1]
  · simp [h1, S.h_ne h1]

/-- **`k(v)`**, by the kinds of the neighbours: `k = t + z`, `t = m + 2 p + o`. -/
theorem load_eq (v : V) : load 𝔾 v = mm 𝔾 v + 2 * pp x v + oo x h v + (2 * zc x v + zh x h v) := by
  rw [load_split, Finset.sum_congr rfl fun u _ => S.num_eq u,
    Finset.sum_congr rfl fun u _ => show numBases 𝔾 u - 1 = 2 * (if numBases 𝔾 u = 3 then 1 else 0) + if u = h then 1 else 0 by
      have := S.num_eq u; omega]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_ite_eq']
  unfold mm pp zc oo zh; ring

/-! ### Neighbours of the centres -/

theorem hi_apart {c d : V} (hc : numBases 𝔾 c = 3) (hd : numBases 𝔾 d = 3) : ¬(𝔾).Adj c d := S.apart c d hc hd

theorem hi_com {c d : V} (hc : numBases 𝔾 c = 3) (hd : numBases 𝔾 d = 3) (hcom : Com 𝔾 c d) : c = d := by
  by_contra hne; exact S.hi_apart hc hd (com_adj hcom hne)

/-- A private ray has at most one high mate. -/
theorem hi_unique {v c d : V} (hv : numBases 𝔾 v = 1) (hc : numBases 𝔾 c = 3) (hd : numBases 𝔾 d = 3) (h1 : Com 𝔾 v c)
    (h2 : Com 𝔾 v d) : c = d := by
  obtain ⟨t, t1, t2, t3⟩ := h1
  obtain ⟨s, s1, s2, s3⟩ := h2
  obtain rfl := base_private hv t1 s1 t2 s2
  exact S.hi_com hc hd ⟨t, t1, t3, s3⟩

theorem zc_le {v : V} (hv : numBases 𝔾 v = 1) : zc x v ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
    exact S.hi_unique hv a2 b2 (mem_mates.1 a1).2 (mem_mates.1 b1).2

theorem pp_hi {c : V} (hc : numBases 𝔾 c = 3) : pp x c = 0 := by
  by_contra hn
  obtain ⟨d, h1, h2⟩ := pp_pos.1 (Nat.pos_of_ne_zero hn)
  exact S.hi_apart hc h2 h1.1

theorem zc_hi {c : V} (hc : numBases 𝔾 c = 3) : zc x c = 0 := by
  by_contra hn
  obtain ⟨d, h0, h1, h2⟩ := zc_pos.1 (Nat.pos_of_ne_zero hn)
  exact h0 (S.hi_com hc h2 h1).symm

omit S in
theorem oo_self : oo x h h = 0 := by
  unfold oo; rw [if_neg]; intro hh; exact (mem_par.1 hh).1.ne rfl
omit S in
theorem zh_self : zh x h h = 0 := by
  unfold zh; rw [if_neg]; intro hh; exact (mem_mates.1 hh).1 rfl

theorem load_hi {c : V} (hc : numBases 𝔾 c = 3) : load 𝔾 c = mm 𝔾 c + oo x h c + zh x h c := by
  rw [S.load_eq, S.pp_hi hc, S.zc_hi hc]; omega

theorem load_h : load 𝔾 h = 2 * zc x h + mm 𝔾 h + 2 * pp x h := by
  rw [S.load_eq, oo_self, zh_self]; omega

/-- `h` is not an extra neighbour and a mate at once. -/
theorem oo_zh (v : V) : oo x h v + zh x h v ≤ 1 := by
  by_contra hn
  have h1 := oo_le (x := x) (h := h) v
  have h2 := zh_le (x := x) (h := h) v
  have h3 : oo x h v = 1 := by omega
  have h4 : zh x h v = 1 := by omega
  exact not_com (oo_one.1 h3) (zh_one.1 h4).2

/-- `h ⟂ v`. -/
theorem oo_zh_of_adj {v : V} (ha : (𝔾).Adj v h) : oo x h v + zh x h v = 1 := by
  have h1 := S.oo_zh v
  rcases adj_split ha with a | a
  · have := oo_one.2 a; omega
  · have := zh_one.2 ⟨ha.ne.symm, a⟩; omega

/-- **At a high centre** `k ≥ 2` and `m ≥ 1`; `m ≥ 2` outside the mixed bases. -/
theorem hi_ge {c : V} (hc : numBases 𝔾 c = 3) : 2 ≤ mm 𝔾 c + zh x h c := by
  have h1 := S.two_le hc
  have h2 : ((mates 𝔾 c).filter fun u => numBases 𝔾 u ≠ 1).card ≤ zh x h c := by
    unfold zh
    split_ifs with hh
    · refine Finset.card_le_one.2 fun a ha b hb => ?_
      have key : ∀ a, a ∈ (mates 𝔾 c).filter (fun u => numBases 𝔾 u ≠ 1) → a = h := fun a ha => by
        obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
        rcases S.rest a with e | e | e
        · exact e
        · exact absurd e a2
        · exact absurd (S.hi_com hc e (mem_mates.1 a1).2).symm (mem_mates.1 a1).1
      rw [key a ha, key b hb]
    · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a a1 a2 => ?_)).le
      rcases S.rest a with e | e | e
      · exact hh (e ▸ a1)
      · exact a2 e
      · exact (mem_mates.1 a1).1 (S.hi_com hc e (mem_mates.1 a1).2).symm
  omega

theorem hi_load_ge {c : V} (hc : numBases 𝔾 c = 3) : 2 ≤ load 𝔾 c := by
  rw [S.load_hi hc]; have := S.hi_ge hc; omega

theorem hi_mm_pos {c : V} (hc : numBases 𝔾 c = 3) : 1 ≤ mm 𝔾 c := by
  have := S.hi_ge hc; have := zh_le (x := x) (h := h) c; omega

theorem load_h_le : 2 * zc x h + mm 𝔾 h + 2 * pp x h ≤ 5 := by
  have := S.load1 h; rw [S.load_h, S.two] at this; omega

theorem mm_ge {v : V} (hv : numBases 𝔾 v = 1) : 1 ≤ mm 𝔾 v := S.mm_pos hv

theorem load_private {v : V} (hv : numBases 𝔾 v = 1) :
    mm 𝔾 v + 2 * pp x v + oo x h v + (2 * zc x v + zh x h v) ≤ 6 := by
  have := S.load1 v; rw [S.load_eq, hv] at this; omega

/-- **At most two high centres are orthogonal to `h`.** -/
theorem not_three {a b c : V} (ha : numBases 𝔾 a = 3) (hb : numBases 𝔾 b = 3) (hc : numBases 𝔾 c = 3) (ab : a ≠ b)
    (ac : a ≠ c) (bc : b ≠ c) (oa : (𝔾).Adj a h) (ob : (𝔾).Adj b h) : ¬(𝔾).Adj c h := by
  intro oc
  have : ({a, b, c} : Finset V) ⊆ {u ∈ partners 𝔾 h | numBases 𝔾 u = 3} ∪ {u ∈ mates 𝔾 h | numBases 𝔾 u = 3} := by
    intro u hu
    have : numBases 𝔾 u = 3 ∧ (𝔾).Adj h u := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [⟨ha, oa.symm⟩, ⟨hb, ob.symm⟩, ⟨hc, oc.symm⟩]
    rcases adj_split this.2 with k | k
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_par.2 k, this.1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨mem_mates.2 ⟨this.2.ne.symm, k⟩, this.1⟩)
  have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  rw [Finset.card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩] at this
  have h1 : 3 ≤ pp x h + zc x h := this
  have := S.load_h_le
  have := pp_le (x := x) h
  omega

/-! ### The count at a base -/

/-- The side rays at `p` in the base `p, q, r`: extra neighbours, and mates in further bases. -/
theorem side_sub {p q r : V} (pq : (𝔾).Adj p q) (pr : (𝔾).Adj p r) (hm : mm 𝔾 p ≤ 1)
    (hc : ∀ u, Com 𝔾 p u → numBases 𝔾 u ≠ 1 → u = p ∨ u = q ∨ u = r) : (side 𝔾 p q r).Subsingleton := by
  have key : ∀ u ∈ side 𝔾 p q r, u ∈ partners 𝔾 p := by
    rintro u ⟨h1, t, h2, h4, h5, h6⟩
    refine mem_par.2 (partner_iff.2 ⟨h1, fun ⟨s, hs, ps, us⟩ => ?_⟩)
    by_cases hu : numBases 𝔾 u = 1
    · exact h5 (base_private hu hs (mem_bases.2 h2) us h4 ▸ ps)
    · rcases hc u ⟨s, hs, ps, us⟩ hu with rfl | rfl | rfl
      · exact h1.ne rfl
      · exact (h6 u h4).1 rfl
      · exact (h6 u h4).2.1 rfl
  exact fun u hu w hw => Finset.card_le_one.1 hm u (key u hu) w (key w hw)

/-- **Rule B with the count at a base**: `T + r(p) + r(q) + r(r) - 4 - k(p) - k(q) - k(r)` untouched bases; at least two if there is
at most one side ray at `p`, at least three if also at `q`. -/
theorem rule_B' {p q r : V} (pq : (𝔾).Adj p q) (pr : (𝔾).Adj p r) (qr : (𝔾).Adj q r) :
    load 𝔾 p + load 𝔾 q + load 𝔾 r ≤ 8 + (numBases 𝔾 p + numBases 𝔾 q + numBases 𝔾 r) ∧
    ((side 𝔾 p q r).Subsingleton → load 𝔾 p + load 𝔾 q + load 𝔾 r ≤ 6 + (numBases 𝔾 p + numBases 𝔾 q + numBases 𝔾 r)) ∧
    ((side 𝔾 p q r).Subsingleton → (side 𝔾 q p r).Subsingleton →
      load 𝔾 p + load 𝔾 q + load 𝔾 r ≤ 5 + (numBases 𝔾 p + numBases 𝔾 q + numBases 𝔾 r)) := by
  have hc := away_count S.sq pq pr qr
  rw [S.card_bases] at hc
  obtain ⟨-, h2, h3⟩ := ruleBCount 𝔾 x S.ks.embedding (fun a b hab h => ⟨hab.symm, h⟩) S.ks.uncol p q r pq pr qr
  refine ⟨by omega, fun a => ?_, fun a b => ?_⟩
  · have := h2 a; omega
  · have := h3 a b; omega

end Stars
end OrdinaryStars
