import TwoThreefold.Main
import TurnsHarmonic.Rules
import RuleB.Rule

/-!
# Sections 1 and 2 of 056q for any multiplicities: the frame rules, sole extra neighbours, the count at a base

`System x`: a ray-critical system of at most thirty rays with exactly twelve bases in which the rays in three bases are pairwise
nonorthogonal (056n).  Rays in two bases are allowed, so these facts also serve 056s.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeStars

open EndPrices
open SharedWinner (basesAt Shared)
open TurnsHarmonic (Com mem_par mate_base mem_mates_of adj_split noSq sum_adj)
open TwoThreefold (load)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- A ray-critical uncolourable family of at most thirty rays, exactly twelve bases, no two rays in three bases orthogonal. -/
structure System (x : V → E) : Prop where
  twelve : TwoThreefold.Twelve x
  apart : ∀ v w, numBases (orthGraph x) v = 3 → numBases (orthGraph x) w = 3 → ¬(orthGraph x).Adj v w

/-! ### Graph lemmas -/

theorem com_symm {v u : V} (h : Com 𝔾 v u) : Com 𝔾 u v := by
  obtain ⟨t, h1, h2, h3⟩ := h; exact ⟨t, h1, h3, h2⟩

theorem not_com {v u : V} (h : Partner 𝔾 v u) : ¬Com 𝔾 v u := (partner_iff.1 h).2

theorem touched_eq (v : V) : TwoThreefold.touched 𝔾 v = touched 𝔾 v := rfl

theorem sq_of (hN : NoSquare 𝔾) : TwoThreefold.NoSquare 𝔾 :=
  fun a b c d ac bd h1 h2 h3 h4 => hN a c b d ac bd h1 h4.symm h2.symm h3

theorem touched_load (hN : NoSquare 𝔾) (v : V) : (touched 𝔾 v).card = load 𝔾 v + numBases 𝔾 v :=
  TwoThreefold.touched_card (sq_of hN) v

/-- `k(v)`: extra neighbours count with their multiplicity, mates with one less. -/
theorem load_split (v : V) : load 𝔾 v = ∑ u ∈ partners 𝔾 v, numBases 𝔾 u + ∑ u ∈ mates 𝔾 v, (numBases 𝔾 u - 1) := by
  unfold TwoThreefold.load
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => Partner 𝔾 v u)]
  congr 1
  · rw [Finset.filter_filter]
    refine Finset.sum_congr ?_ fun u hu => ?_
    · ext u; simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    · unfold TwoThreefold.cost
      exact if_neg (not_com (mem_par.1 hu))
  · rw [Finset.filter_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hu
    unfold TwoThreefold.cost
    exact if_pos ((adj_split h1).resolve_left h2)

/-- The only base of a ray in one base. -/
theorem base_private {v : V} (h : numBases 𝔾 v = 1) {t t' : Finset V} (ht : t ∈ bases 𝔾) (ht' : t' ∈ bases 𝔾) (hv : v ∈ t)
    (hv' : v ∈ t') : t = t' :=
  Finset.card_le_one.1 (le_of_eq h) t (mem_basesAt.2 ⟨ht, hv⟩) t' (mem_basesAt.2 ⟨ht', hv'⟩)

/-- A base that touches two rays of the base `t` meets `t`. -/
theorem meets (hN : NoSquare 𝔾) {t t' : Finset V} (ht : t ∈ bases 𝔾) {a b : V} (ha : a ∈ t) (hb : b ∈ t)
    (hab : a ≠ b) (h1 : t' ∈ touched 𝔾 a) (h2 : t' ∈ touched 𝔾 b) : ∃ c ∈ t, c ∈ t' := by
  obtain ⟨ht', p, hp, hap⟩ := Finset.mem_filter.1 h1
  obtain ⟨-, q, hq, hbq⟩ := Finset.mem_filter.1 h2
  have adj := adj_of ht ha hb hab
  by_cases hpb : p = b
  · exact ⟨b, hb, hpb ▸ hp⟩
  by_cases hqa : q = a
  · exact ⟨a, ha, hqa ▸ hq⟩
  by_cases hpq : p = q
  · subst hpq
    exact ⟨p, mem_of_two hN ht ha hb hab hap.symm hbq.symm, hp⟩
  · exact (hN a q p b (fun h => hqa h.symm) hpb hap adj (adj_of ht' hq hp (Ne.symm hpq)) hbq.symm).elim

/-- Every base that meets `t` is touched by every ray of `t`. -/
theorem touched_meets {t t' : Finset V} (ht : t ∈ bases 𝔾) (ht' : t' ∈ bases 𝔾) {a c : V} (ha : a ∈ t) (hc : c ∈ t)
    (hc' : c ∈ t') : t' ∈ touched 𝔾 a := by
  by_cases h : c = a
  · subst h
    obtain ⟨y, hy, hyc⟩ := Finset.exists_mem_ne (s := t') (by rw [(mem_bases.1 ht').card_eq]; norm_num) c
    exact Finset.mem_filter.2 ⟨ht', y, hy, adj_of ht' hc' hy hyc.symm⟩
  · exact Finset.mem_filter.2 ⟨ht', c, hc', adj_of ht ha hc (Ne.symm h)⟩

/-- **The count at a base** `F = {p, q, r}`: with `U` bases untouched by `F`, `T` bases in all,
`U + k(p) + k(q) + k(r) + 4 = T + r(p) + r(q) + r(r)`. -/
theorem away_count (hN : NoSquare 𝔾) {p q r : V} (pq : (𝔾).Adj p q) (pr : (𝔾).Adj p r) (qr : (𝔾).Adj q r) :
    (away 𝔾 p q r).card + (load 𝔾 p + load 𝔾 q + load 𝔾 r) + 4 =
      (bases 𝔾).card + (numBases 𝔾 p + numBases 𝔾 q + numBases 𝔾 r) := by
  have hF : ({p, q, r} : Finset V) ∈ bases 𝔾 := base_of pq pr qr
  have mp : p ∈ ({p, q, r} : Finset V) := by simp
  have mq : q ∈ ({p, q, r} : Finset V) := by simp
  have mr : r ∈ ({p, q, r} : Finset V) := by simp
  set F : Finset V := {p, q, r} with hFd
  let M := {t ∈ bases 𝔾 | ∃ c ∈ F, c ∈ t}
  have hM : ∀ a ∈ F, M ⊆ touched 𝔾 a := fun a ha t ht => by
    obtain ⟨h1, c, h2, h3⟩ := Finset.mem_filter.1 ht
    exact touched_meets hF h1 ha h2 h3
  -- the bases that meet `F`
  have cM : M.card + 2 = numBases 𝔾 p + numBases 𝔾 q + numBases 𝔾 r := by
    let A := fun a => (basesAt (bases 𝔾) a).erase F
    have eA : ∀ a ∈ F, (A a).card + 1 = numBases 𝔾 a := fun a ha =>
      Finset.card_erase_add_one (mem_basesAt.2 ⟨hF, ha⟩)
    have dA : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (A a) (A b) := by
      intro a ha b hb hab
      rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h1
      exact h3 (base_unique hN (mem_basesAt.1 h4).1 hF hab (mem_basesAt.1 h4).2
        (mem_basesAt.1 (Finset.mem_erase.1 h2).2).2 ha hb)
    have e : M = insert F (A p ∪ A q ∪ A r) := by
      ext t
      simp only [M, A, Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_erase, mem_basesAt]
      constructor
      · rintro ⟨h1, c, h2, h3⟩
        by_cases h : t = F
        · exact Or.inl h
        · rw [hFd, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl <;> simp [h, h1, h3]
      · rintro (rfl | ((h | h) | h))
        exacts [⟨hF, p, mp, mp⟩, ⟨h.2.1, p, mp, h.2.2⟩, ⟨h.2.1, q, mq, h.2.2⟩, ⟨h.2.1, r, mr, h.2.2⟩]
    have := eA p mp; have := eA q mq; have := eA r mr
    rw [e, Finset.card_insert_of_notMem (by simp [A]), Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.2 ⟨dA p mp r mr pr.ne, dA q mq r mr qr.ne⟩),
      Finset.card_union_of_disjoint (dA p mp q mq pq.ne)]
    omega
  have cN : ∀ a ∈ F, (touched 𝔾 a \ M).card + M.card = load 𝔾 a + numBases 𝔾 a := fun a ha => by
    rw [Finset.card_sdiff_add_card_eq_card (hM a ha), touched_load hN]
  have dN : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (touched 𝔾 a \ M) (touched 𝔾 b \ M) := by
    intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 h1
    obtain ⟨c, h5, h6⟩ := meets hN hF ha hb hab h3 (Finset.mem_sdiff.1 h2).1
    exact h4 (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h3).1, c, h5, h6⟩)
  have e : bases 𝔾 = away 𝔾 p q r ∪ (M ∪ (touched 𝔾 p \ M ∪ touched 𝔾 q \ M ∪ touched 𝔾 r \ M)) := by
    ext t
    constructor
    · intro ht
      by_cases h : t ∈ away 𝔾 p q r
      · exact Finset.mem_union_left _ h
      refine Finset.mem_union_right _ ?_
      by_cases h' : t ∈ M
      · exact Finset.mem_union_left _ h'
      refine Finset.mem_union_right _ ?_
      have : ∃ v ∈ t, ¬(v ≠ p ∧ v ≠ q ∧ v ≠ r ∧ ¬(𝔾).Adj p v ∧ ¬(𝔾).Adj q v ∧ ¬(𝔾).Adj r v) := by
        by_contra hn; push Not at hn
        exact h (Finset.mem_filter.2 ⟨ht, hn⟩)
      obtain ⟨v, hv, hv'⟩ := this
      have nF : v ∉ F := fun h => h' (Finset.mem_filter.2 ⟨ht, v, h, hv⟩)
      simp only [hFd, Finset.mem_insert, Finset.mem_singleton, not_or] at nF
      have : (𝔾).Adj p v ∨ (𝔾).Adj q v ∨ (𝔾).Adj r v := by tauto
      simp only [Finset.mem_union, Finset.mem_sdiff]
      rcases this with o | o | o
      · exact Or.inl (Or.inl ⟨Finset.mem_filter.2 ⟨ht, v, hv, o⟩, h'⟩)
      · exact Or.inl (Or.inr ⟨Finset.mem_filter.2 ⟨ht, v, hv, o⟩, h'⟩)
      · exact Or.inr ⟨Finset.mem_filter.2 ⟨ht, v, hv, o⟩, h'⟩
    · intro h
      simp only [Finset.mem_union, Finset.mem_sdiff] at h
      rcases h with h | h | ((h | h) | h)
      · exact (Finset.mem_filter.1 h).1
      · exact (Finset.mem_filter.1 h).1
      all_goals exact (Finset.mem_filter.1 h.1).1
  have d1 : Disjoint (away 𝔾 p q r) (M ∪ (touched 𝔾 p \ M ∪ touched 𝔾 q \ M ∪ touched 𝔾 r \ M)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    have h1 := (Finset.mem_filter.1 h1).2
    simp only [Finset.mem_union, Finset.mem_sdiff] at h2
    have nt : ∀ a, (a = p ∨ a = q ∨ a = r) → t ∉ touched 𝔾 a := by
      rintro a ha h
      obtain ⟨-, u, hu, o⟩ := Finset.mem_filter.1 h
      obtain ⟨-, -, -, k1, k2, k3⟩ := h1 u hu
      rcases ha with rfl | rfl | rfl
      exacts [k1 o, k2 o, k3 o]
    rcases h2 with h | ((h | h) | h)
    · obtain ⟨-, c, h3, h4⟩ := Finset.mem_filter.1 h
      obtain ⟨k1, k2, k3, -⟩ := h1 c h4
      simp only [hFd, Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with h3 | h3 | h3
      exacts [k1 h3, k2 h3, k3 h3]
    · exact nt p (Or.inl rfl) h.1
    · exact nt q (Or.inr (Or.inl rfl)) h.1
    · exact nt r (Or.inr (Or.inr rfl)) h.1
  have d2 : Disjoint M (touched 𝔾 p \ M ∪ touched 𝔾 q \ M ∪ touched 𝔾 r \ M) := by
    simp only [Finset.disjoint_union_right]
    exact ⟨⟨Finset.disjoint_sdiff, Finset.disjoint_sdiff⟩, Finset.disjoint_sdiff⟩
  have c := congrArg Finset.card e
  rw [Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint
    (Finset.disjoint_union_left.2 ⟨dN p mp r mr pr.ne, dN q mq r mr qr.ne⟩),
    Finset.card_union_of_disjoint (dN p mp q mq pq.ne)] at c
  have := cN p mp; have := cN q mq; have := cN r mr
  omega

namespace System
variable (S : System x)
include S

theorem ks : IsKS x := S.twelve.ks
theorem rays : BowTies.IsRays x := ⟨S.ks.ne_zero, S.ks.not_parallel⟩
theorem sq : NoSquare 𝔾 := noSq S.rays
theorem card_bases : (bases 𝔾).card = 12 := S.twelve.twelve
theorem one_le (v : V) : 1 ≤ numBases 𝔾 v := S.twelve.one_le v
theorem le_three (v : V) : numBases 𝔾 v ≤ 3 := S.twelve.le_three v

theorem covered (v : V) : ∃ t ∈ bases 𝔾, v ∈ t := by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (S.one_le v)
  exact ⟨t, mem_basesAt.1 ht⟩

/-- `k(v) ≤ 7 - r(v)`. -/
theorem load1 (v : V) : load 𝔾 v + numBases 𝔾 v ≤ 7 := by
  have h := TwoThreefold.load_bound S.ks S.twelve.order v
  rw [S.twelve.twelve] at h
  exact Nat.le_of_add_le_add_right (b := 5) h

/-- `k(v) + k(u) ≤ 8` for an extra pair. -/
theorem load2 {v u : V} (h : Partner 𝔾 v u) : load 𝔾 v + load 𝔾 u ≤ 8 := by
  have h := TwoThreefold.pair_load_bound S.ks h.1 (not_com h)
  rw [S.twelve.twelve] at h
  exact Nat.le_of_add_le_add_right (b := 4) h

/-- A private ray has an extra neighbour. -/
theorem mm_pos {v : V} (h : numBases 𝔾 v = 1) : 1 ≤ mm 𝔾 v := by
  obtain ⟨w, h1, h2⟩ := TwoThreefold.private_extra S.twelve.critical S.ks h
  exact Finset.card_pos.2 ⟨w, mem_par.2 (partner_iff.2 ⟨h1, h2⟩)⟩

/-- **Rule V, as used in section 1** (form 1 of 056s, section 1): `r(v) + k(v) ≥ 6`, `z ≠ v` in three bases.  Then `v ⊥ z`, or a
neighbour of `v` is a mate of `z`, or a neighbour of `z` is a mate of `v`. -/
theorem rule_V {v z : V} (h6 : 6 ≤ load 𝔾 v + numBases 𝔾 v) (hz : numBases 𝔾 z = 3) (hvz : v ≠ z) :
    (𝔾).Adj v z ∨ (∃ u, (𝔾).Adj v u ∧ Com 𝔾 z u ∧ u ≠ z) ∨ ∃ u, (𝔾).Adj z u ∧ Com 𝔾 v u ∧ u ≠ v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c0, c1, c2⟩ := hcon
  rcases ruleVFull 𝔾 x S.ks.embedding (fun a b hab h => ⟨hab, h⟩) S.ks.uncol v z hvz with h | ⟨a, b, h1, h2, h3, h4⟩
  · have h3 := Finset.card_filter_add_card_filter_not (s := bases 𝔾) (fun t => ∃ u ∈ t, (𝔾).Adj v u)
    have h4 : {t ∈ bases 𝔾 | ∃ u ∈ t, (𝔾).Adj v u}.card = load 𝔾 v + numBases 𝔾 v := touched_load S.sq v
    rw [h4, S.card_bases] at h3
    have h8 : ({t ∈ (𝔾).cliqueFinset 3 | ∀ u ∈ t, u ≠ v ∧ u ≠ z ∧ ¬(𝔾).Adj v u} ∪ basesAt (bases 𝔾) z).card ≤
        {t ∈ bases 𝔾 | ¬∃ u ∈ t, (𝔾).Adj v u}.card := by
      refine Finset.card_le_card (Finset.union_subset ?_ ?_)
      · intro t ht
        obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
        exact Finset.mem_filter.2 ⟨t1, fun ⟨u, hu, hvu⟩ => (t2 u hu).2.2 hvu⟩
      · intro t ht
        obtain ⟨t1, t2⟩ := mem_basesAt.1 ht
        refine Finset.mem_filter.2 ⟨t1, fun ⟨u, hu, hvu⟩ => ?_⟩
        by_cases huz : u = z
        · exact c0 (huz ▸ hvu)
        · exact huz (c1 u hvu ⟨t, t1, t2, hu⟩)
    rw [Finset.card_union_of_disjoint] at h8
    · have h9 : (basesAt (bases 𝔾) z).card = 3 := hz
      omega
    · rw [Finset.disjoint_left]
      intro t ht ht'
      exact ((Finset.mem_filter.1 ht).2 z (mem_basesAt.1 ht').2).2.1 rfl
  · exact h1.ne' (c2 a h4 ⟨{v, a, b}, base_of h1 h2 h3, by simp, by simp⟩)

/-- **Rule B with the count** at a base: `T + r(p) + r(q) + r(r) - 4 - k(p) - k(q) - k(r)` untouched bases; at least two if `p` has at
most one extra neighbour and is in one base only, at least three if `q` is so too. -/
theorem rule_B {p q r : V} (pq : (𝔾).Adj p q) (pr : (𝔾).Adj p r) (qr : (𝔾).Adj q r) (hp : numBases 𝔾 p = 1) (mp : mm 𝔾 p ≤ 1) :
    load 𝔾 p + load 𝔾 q + load 𝔾 r ≤ 6 + (1 + numBases 𝔾 q + numBases 𝔾 r) ∧
    (numBases 𝔾 q = 1 → mm 𝔾 q ≤ 1 → load 𝔾 p + load 𝔾 q + load 𝔾 r ≤ 5 + (1 + numBases 𝔾 q + numBases 𝔾 r)) := by
  have hc := away_count S.sq pq pr qr
  rw [S.card_bases] at hc
  obtain ⟨-, h2, h3⟩ := ruleBCount 𝔾 x S.ks.embedding (fun a b hab h => ⟨hab.symm, h⟩) S.ks.uncol p q r pq pr qr
  have sub : ∀ {a b c : V}, (𝔾).Adj a b → (𝔾).Adj a c → (𝔾).Adj b c → numBases 𝔾 a = 1 → mm 𝔾 a ≤ 1 →
      (side 𝔾 a b c).Subsingleton := by
    intro a b c ab ac bc ha ma
    have key : ∀ u ∈ side 𝔾 a b c, u ∈ partners 𝔾 a := by
      rintro u ⟨h1, t, -, h4, h5, h6⟩
      refine mem_par.2 (partner_iff.2 ⟨h1, fun ⟨s, hs, as, us⟩ => ?_⟩)
      have := base_private ha hs (base_of ab ac bc) as (by simp)
      rw [this] at us
      simp only [Finset.mem_insert, Finset.mem_singleton] at us
      rcases us with rfl | rfl | rfl
      · exact h1.ne rfl
      · exact (h6 u h4).1 rfl
      · exact (h6 u h4).2.1 rfl
    exact fun u hu w hw => Finset.card_le_one.1 ma u (key u hu) w (key w hw)
  refine ⟨?_, fun hq mq => ?_⟩
  · have := h2 (sub pq pr qr hp mp); omega
  · have := h3 (sub pq pr qr hp mp) (sub pq.symm qr pr hq mq); omega

/-- A choice of rays without a right angle that contains `y` and meets all bases of `F`, if at most eight of them miss `y`. -/
theorem choice {y : V} {F : Finset (Finset V)} (hF : F ⊆ bases 𝔾) (h8 : (F.filter fun t => y ∉ t).card ≤ 8) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬(𝔾).Adj a b) ∧ y ∈ c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := by
  obtain ⟨c, h1, h2, h3⟩ := NineRequired.exists_choice (x := x) ⟨S.ks.ne_zero, S.ks.not_parallel⟩ (v := y)
    (F := F.filter fun t => y ∉ t) (fun t ht => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      exact ⟨SixResidual.isBase_of (SixResidual.ks_system S.ks).1 t (hF h1), h2⟩) h8
  refine ⟨c, fun a ha b hb o => h1 a ha b hb o.1 o.2, h2, fun t ht => ?_⟩
  by_cases hy : y ∈ t
  · exact ⟨y, hy, h2⟩
  · exact h3 t (Finset.mem_filter.2 ⟨ht, hy⟩)

theorem card_missing {y : V} (hy : numBases 𝔾 y = 3) : ((bases 𝔾).filter fun t => y ∉ t).card = 9 := by
  have := Finset.card_filter_add_card_filter_not (s := bases 𝔾) (fun t => y ∈ t)
  have h : ((bases 𝔾).filter fun t => y ∈ t).card = 3 := hy
  rw [S.card_bases] at this; omega

/-- **The sole extra neighbour of a private ray is not joined to a ray in three bases** (section 1; 056s, section 1). -/
theorem no_target {a w y : V} (ha : numBases 𝔾 a = 1) (hm : mm 𝔾 a = 1) (haw : Partner 𝔾 a w) (hy : numBases 𝔾 y = 3)
    (hwy : (𝔾).Adj w y) : False := by
  obtain ⟨F, hF, aF⟩ := S.covered a
  have hay : a ≠ y := by rintro rfl; omega
  have nay : ¬(𝔾).Adj a y := fun h => haw.2 ⟨y, h, hwy⟩
  have yF : y ∉ F := fun h => nay (adj_of hF aF h hay)
  obtain ⟨c, h1, h2, h3⟩ := S.choice (y := y) (F := (bases 𝔾).erase F) (Finset.erase_subset _ _) (by
    have h9 := S.card_missing hy
    have : ((bases 𝔾).erase F).filter (fun t => y ∉ t) = ((bases 𝔾).filter fun t => y ∉ t).erase F := by
      ext t; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [this, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hF, yF⟩), h9])
  have wc : w ∉ c := fun h => h1 w h y h2 hwy
  obtain ⟨t, ht, miss⟩ := S.ks.uncol c h1
  have htF : t = F := by
    by_contra h
    obtain ⟨u, hu, huc⟩ := h3 t (Finset.mem_erase.2 ⟨h, ht⟩)
    exact miss u hu huc
  subst htF
  -- `a` can be set to one
  have za : ∀ u ∈ c, ¬(𝔾).Adj a u := by
    intro u hu o
    rcases adj_split o with h | ⟨s, hs, as, us⟩
    · exact wc (Finset.card_le_one.1 hm.le u (mem_par.2 h) w (mem_par.2 haw) ▸ hu)
    · exact miss u (base_private ha hs hF as aF ▸ us) hu
  obtain ⟨s, hs, miss'⟩ := S.ks.uncol (insert a c) (by
    rintro u (rfl | hu) v (rfl | hv)
    · exact (𝔾).loopless.irrefl _
    · exact za v hv
    · exact fun o => za u hu o.symm
    · exact h1 u hu v hv)
  by_cases h : s = t
  · subst h; exact miss' a aF (Or.inl rfl)
  · obtain ⟨u, hu, huc⟩ := h3 s (Finset.mem_erase.2 ⟨h, hs⟩)
    exact miss' u hu (Or.inr huc)

/-- **At a ray in three bases, the extra neighbours and the mates in further bases are at least two together** (section 1;
056s, section 1). -/
theorem two_le {c : V} (hc : numBases 𝔾 c = 3) : 2 ≤ mm 𝔾 c + ((mates 𝔾 c).filter fun u => numBases 𝔾 u ≠ 1).card := by
  by_contra hlt
  let N := partners 𝔾 c ∪ (mates 𝔾 c).filter fun u => numBases 𝔾 u ≠ 1
  have hN : N.card ≤ 1 := (Finset.card_union_le _ _).trans (by unfold mm at hlt; omega)
  let F := (bases 𝔾).filter fun t => c ∉ t
  have cF : F.card = 9 := S.card_missing hc
  -- a choice for the nine bases without `c`, with the ray of `N` zero
  obtain ⟨s, h1, h2, h3⟩ : ∃ s : Set V, (∀ a ∈ s, ∀ b ∈ s, ¬(𝔾).Adj a b) ∧ (∀ u ∈ N, u ∉ s) ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ s := by
    by_cases hne : N.Nonempty
    · obtain ⟨u, hu⟩ := hne
      have : ∃ B ∈ F, u ∈ B := by
        rcases Finset.mem_union.1 hu with h | h
        · obtain ⟨B, hB, uB⟩ := S.covered u
          exact ⟨B, Finset.mem_filter.2 ⟨hB, fun cB => not_com (mem_par.1 h) ⟨B, hB, cB, uB⟩⟩, uB⟩
        · obtain ⟨m1, m2⟩ := Finset.mem_filter.1 h
          obtain ⟨huc, A, hA, cA, uA⟩ := mate_base m1
          obtain ⟨B, hB, hBA⟩ := Finset.exists_mem_ne (s := basesAt (bases 𝔾) u)
            (by have := S.one_le u; unfold numBases at this m2; omega) A
          obtain ⟨hB, uB⟩ := mem_basesAt.1 hB
          exact ⟨B, Finset.mem_filter.2 ⟨hB, fun cB => hBA (base_unique S.sq hB hA huc uB cB uA cA)⟩, uB⟩
      obtain ⟨B, hBF, uB⟩ := this
      have hB := (Finset.mem_filter.1 hBF).1
      obtain ⟨y, hy, hyu⟩ := Finset.exists_mem_ne (s := B) (by rw [(mem_bases.1 hB).card_eq]; norm_num) u
      obtain ⟨s, h1, h2, h3⟩ := S.choice (y := y) (F := F) (Finset.filter_subset _ _) (by
        have : F.filter (fun t => y ∉ t) ⊆ F.erase B := fun t ht => by
          obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ht
          exact Finset.mem_erase.2 ⟨by rintro rfl; exact a2 hy, a1⟩
        have := Finset.card_le_card this
        rw [Finset.card_erase_of_mem hBF, cF] at this; exact this)
      refine ⟨s, h1, fun v hv hvs => ?_, h3⟩
      obtain rfl := Finset.card_le_one.1 hN v hv u hu
      exact h1 v hvs y h2 (adj_of hB uB hy hyu.symm)
    · obtain ⟨B, hB⟩ : F.Nonempty := Finset.card_pos.1 (by omega)
      have hB' := (Finset.mem_filter.1 hB).1
      obtain ⟨y, hy⟩ : B.Nonempty := Finset.card_pos.1 (by rw [(mem_bases.1 hB').card_eq]; norm_num)
      obtain ⟨s, h1, h2, h3⟩ := S.choice (y := y) (F := F) (Finset.filter_subset _ _) (by
        have : F.filter (fun t => y ∉ t) ⊆ F.erase B := fun t ht => by
          obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ht
          exact Finset.mem_erase.2 ⟨by rintro rfl; exact a2 hy, a1⟩
        have := Finset.card_le_card this
        rw [Finset.card_erase_of_mem hB, cF] at this; exact this)
      exact ⟨s, h1, fun u hu => absurd ⟨u, hu⟩ hne, h3⟩
  obtain ⟨t, ht, miss⟩ := S.ks.uncol {w | w ∈ s ∧ ¬(𝔾).Adj c w ∨ w = c} (by
    rintro u (⟨hu, hu'⟩ | rfl) w (⟨hw, hw'⟩ | rfl)
    · exact h1 u hu w hw
    · exact fun o => hu' o.symm
    · exact hw'
    · exact (𝔾).loopless.irrefl _)
  have ct : c ∉ t := fun h => miss c h (Or.inr rfl)
  obtain ⟨a, hat, has⟩ := h3 t (Finset.mem_filter.2 ⟨ht, ct⟩)
  have ca : (𝔾).Adj c a := by by_contra h; exact miss a hat (Or.inl ⟨has, h⟩)
  rcases adj_split ca with h | ⟨A, hA, cA, aA⟩
  · exact h2 a (Finset.mem_union_left _ (mem_par.2 h)) has
  · by_cases ha : numBases 𝔾 a = 1
    · exact ct (base_private ha hA ht aA hat ▸ cA)
    · exact h2 a (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨mem_mates_of hA cA aA ca.ne', ha⟩)) has

end System
end ThreeStars
