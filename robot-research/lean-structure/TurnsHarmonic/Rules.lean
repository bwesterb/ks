import TurnsHarmonic.Total

/-!
# Which rays must have fewer than two extra pairs

The two lower bounds for `d` of section 5, from Rule V.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TurnsHarmonic

open SharedWinner (basesAt Shared)
open EndPrices
open EndpointCaps (numWith Sh mem_Sh)

variable {V : Type} [Fintype V] {x : V → E} {s : ℕ}

local notation "𝔾" => orthGraph x

/-- In a common base. -/
def Com (G : SimpleGraph V) (v w : V) : Prop := ∃ t ∈ bases G, v ∈ t ∧ w ∈ t

omit [Fintype V] in
theorem mem_mates_of [Fintype V] {t : Finset V} {v u : V} (ht : t ∈ bases 𝔾) (hv : v ∈ t) (hu : u ∈ t) (hne : u ≠ v) :
    u ∈ mates 𝔾 v := by
  simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨adj_of ht hv hu hne.symm, fun h => (partner_iff.1 h).2 ⟨t, ht, hv, hu⟩⟩

theorem shared_of_two {A B : Finset V} {c : V} (hA : A ∈ bases 𝔾) (hB : B ∈ bases 𝔾) (h : A ≠ B) (ha : c ∈ A)
    (hb : c ∈ B) : IsShared 𝔾 c :=
  Finset.one_lt_card.2 ⟨A, mem_basesAt.2 ⟨hA, ha⟩, B, mem_basesAt.2 ⟨hB, hb⟩, h⟩

theorem adj_split {v u : V} (h : (𝔾).Adj v u) : Partner 𝔾 v u ∨ Com 𝔾 v u := by
  by_cases hc : Com 𝔾 v u
  exacts [Or.inr hc, Or.inl (partner_iff.2 ⟨h, hc⟩)]

/-- At most one shared mate. -/
theorem zz_unique {u a b : V} (h : zz 𝔾 u ≤ 1) (ha : IsShared 𝔾 a) (hb : IsShared 𝔾 b) (h1 : a ∈ mates 𝔾 u)
    (h2 : b ∈ mates 𝔾 u) : a = b :=
  Finset.card_le_one.1 h a (Finset.mem_filter.2 ⟨h1, ha⟩) b (Finset.mem_filter.2 ⟨h2, hb⟩)

theorem qq_unique {u a b : V} (h : qq 𝔾 u ≤ 1) (ha : IsShared 𝔾 a) (hb : IsShared 𝔾 b) (h1 : Partner 𝔾 u a)
    (h2 : Partner 𝔾 u b) : a = b :=
  Finset.card_le_one.1 h a (Finset.mem_filter.2 ⟨mem_par.2 h1, ha⟩) b (Finset.mem_filter.2 ⟨mem_par.2 h2, hb⟩)

theorem zz_pos {u a : V} (ha : IsShared 𝔾 a) (h1 : a ∈ mates 𝔾 u) : 0 < zz 𝔾 u :=
  Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨h1, ha⟩⟩

/-- `d`: what the private rays lack to two extra pairs. -/
noncomputable def lack (G : SimpleGraph V) : ℕ := ∑ v with ¬IsShared G v, (2 - mm G v)

theorem lack_one {u : V} (hu : ¬IsShared 𝔾 u) (h : mm 𝔾 u ≤ 1) : 1 ≤ lack 𝔾 :=
  (show 1 ≤ 2 - mm 𝔾 u by omega).trans
    (Finset.single_le_sum (f := fun v => 2 - mm 𝔾 v) (fun _ _ => Nat.zero_le _) (by simp [hu]))

theorem lack_two {u u' : V} (hu : ¬IsShared 𝔾 u) (h : mm 𝔾 u ≤ 1) (hu' : ¬IsShared 𝔾 u') (h' : mm 𝔾 u' ≤ 1)
    (hne : u ≠ u') : 2 ≤ lack 𝔾 := by
  have := Finset.sum_le_sum_of_subset (f := fun v => 2 - mm 𝔾 v) (s := {u, u'})
    (t := Finset.univ.filter fun v => ¬IsShared 𝔾 v) (by
      intro v hv
      rw [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simpa)
  rw [Finset.sum_pair hne] at this
  unfold lack
  omega

namespace Eleven
variable (S : Eleven x s)
include S

/-- Two centres without a common base have no common mate. -/
theorem no_common_mate {v w c : V} (hv : IsShared 𝔾 v) (hw : IsShared 𝔾 w) (hvw : v ≠ w) (hn : ¬Com 𝔾 v w)
    (h1 : Com 𝔾 v c) (h2 : Com 𝔾 w c) : False := by
  obtain ⟨A, hA, vA, cA⟩ := h1
  obtain ⟨B, hB, wB, cB⟩ := h2
  have hcv : v ≠ c := by rintro rfl; exact hn ⟨B, hB, cB, wB⟩
  have hcw : w ≠ c := by rintro rfl; exact hn ⟨A, hA, vA, cA⟩
  have hs : IsShared 𝔾 c := shared_of_two hA hB (by rintro rfl; exact hn ⟨A, hA, vA, wB⟩) cA cB
  exact hvw (zz_unique (S.mate c hs) hv hw (mem_mates_of hA cA vA hcv) (mem_mates_of hB cB wB hcw))

theorem touched_card (v : V) : (touched 𝔾 v).card = numBases 𝔾 v + kk 𝔾 v := touched_flat S.flat S.sq v

/-- **Rule V at equality.** `v`, `w` centres in no common base, not orthogonal, `k(v) = 4`: one of them has an extra pair
with a mate of the other. -/
theorem rule_core {v w : V} (hv : IsShared 𝔾 v) (hw : IsShared 𝔾 w) (hvw : v ≠ w) (hn : ¬Com 𝔾 v w)
    (ha : ¬(𝔾).Adj v w) (hk : kk 𝔾 v = 4) :
    (∃ u, Partner 𝔾 v u ∧ Com 𝔾 w u ∧ u ≠ w) ∨ ∃ u, Partner 𝔾 w u ∧ Com 𝔾 v u ∧ u ≠ v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  have hnv := numBases_eq S.flat v
  have hnw := numBases_eq S.flat w
  rw [ite_eq_left hv] at hnv
  rw [ite_eq_left hw] at hnw
  have h1 := S.touched_card v
  have h3 := Finset.card_filter_add_card_filter_not (s := bases 𝔾) (fun t => ∃ u ∈ t, (𝔾).Adj v u)
  rw [S.eleven] at h3
  have h1' : {t ∈ bases 𝔾 | ∃ u ∈ t, (𝔾).Adj v u}.card = 6 := by
    rw [← show (touched 𝔾 v).card = 6 by omega]; rfl
  rcases ruleVFull 𝔾 x S.ks.embedding (fun a b hab h => ⟨hab, h⟩) S.ks.uncol v w hvw with h | ⟨z, q, h4, h5, h6, h7⟩
  · have h8 : ({t ∈ (𝔾).cliqueFinset 3 | ∀ u ∈ t, u ≠ v ∧ u ≠ w ∧ ¬(𝔾).Adj v u} ∪ basesAt (bases 𝔾) w).card ≤
        {t ∈ bases 𝔾 | ¬∃ u ∈ t, (𝔾).Adj v u}.card := by
      refine Finset.card_le_card (Finset.union_subset ?_ ?_)
      · intro t ht
        obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
        exact Finset.mem_filter.2 ⟨t1, fun ⟨u, hu, hvu⟩ => (t2 u hu).2.2 hvu⟩
      · intro t ht
        obtain ⟨t1, t2⟩ := mem_basesAt.1 ht
        refine Finset.mem_filter.2 ⟨t1, fun ⟨u, hu, hvu⟩ => ?_⟩
        have huw : u ≠ w := by rintro rfl; exact ha hvu
        rcases adj_split hvu with hp | hc
        · exact huw (c1 u hp ⟨t, t1, t2, hu⟩)
        · exact S.no_common_mate hv hw hvw hn hc ⟨t, t1, t2, hu⟩
    rw [Finset.card_union_of_disjoint] at h8
    · have h9 : (basesAt (bases 𝔾) w).card = 2 := hnw
      omega
    · rw [Finset.disjoint_left]
      intro t ht ht'
      exact ((Finset.mem_filter.1 ht).2 w (mem_basesAt.1 ht').2).2.1 rfl
  · have hc : Com 𝔾 v z := ⟨{v, z, q}, base_of h4 h5 h6, by simp, by simp⟩
    rcases adj_split h7 with hp | hc'
    · exact h4.ne' (c2 z hp hc)
    · exact S.no_common_mate hv hw hvw hn hc hc'

/-- What a pair of saturated centres asks for: a private ray with one extra pair, and `v`, `w` are its centres. -/
def Target (x : V → E) (v w u : V) : Prop :=
  ¬IsShared (orthGraph x) u ∧ mm (orthGraph x) u = 1 ∧ (orthGraph x).Adj u v ∧ (orthGraph x).Adj u w ∧
    ∀ c, IsShared (orthGraph x) c → (orthGraph x).Adj u c → c = v ∨ c = w

omit S in
theorem Target.symm {v w u : V} (h : Target x v w u) : Target x w v u :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, fun c h1 h2 => (h.2.2.2.2 c h1 h2).symm⟩

theorem target_of {v w u : V} (hv : IsShared 𝔾 v) (hw : IsShared 𝔾 w) (hk : kk 𝔾 v = 4) (h1 : Partner 𝔾 v u)
    (h2 : Com 𝔾 w u) (huw : u ≠ w) (hu : ¬IsShared 𝔾 u) : Target x v w u := by
  obtain ⟨t, ht, wt, ut⟩ := h2
  have hm := mem_mates_of ht ut wt huw.symm
  have h3 := S.pair h1
  have h4 := zz_pos hw hm
  have h5 := qq_pos (partner_symm h1) hv
  have h6 := qq_le (G := 𝔾) u
  unfold kk at h3 hk
  refine ⟨hu, by omega, h1.1.symm, adj_of ht ut wt huw, fun c hc huc => ?_⟩
  rcases adj_split huc with hp | ⟨A, hA, uA, cA⟩
  · exact Or.inl (qq_unique (by omega) hc hv hp (partner_symm h1))
  · exact Or.inr (zz_unique (by omega) hc hw (mem_mates_of hA uA cA huc.ne') hm)

/-- **Part 1.** -/
theorem part_one {v w : V} (hv : IsShared 𝔾 v) (hw : IsShared 𝔾 w) (hvw : v ≠ w) (hn : ¬Com 𝔾 v w)
    (kv : kk 𝔾 v = 4) (kw : kk 𝔾 w = 4)
    (e1 : ∀ u, IsShared 𝔾 u → u ≠ w → Com 𝔾 w u → ¬Partner 𝔾 v u)
    (e2 : ∀ u, IsShared 𝔾 u → u ≠ v → Com 𝔾 v u → ¬Partner 𝔾 w u) : ∃ u, Target x v w u := by
  have ha : ¬(𝔾).Adj v w := by
    intro h
    rcases adj_split h with h | h
    · have := S.pair h; omega
    · exact hn h
  rcases S.rule_core hv hw hvw hn ha kv with ⟨u, h1, h2, h3⟩ | ⟨u, h1, h2, h3⟩
  · exact ⟨u, S.target_of hv hw kv h1 h2 h3 fun hu => e1 u hu h3 h2 h1⟩
  · exact ⟨u, (S.target_of hw hv kw h1 h2 h3 fun hu => e2 u hu h3 h2 h1).symm⟩

/-- A base that touches two rays of the base `t` meets `t`. -/
theorem meets {t t' : Finset V} (ht : t ∈ bases 𝔾) (ht' : t' ∈ bases 𝔾) {a b : V} (ha : a ∈ t) (hb : b ∈ t)
    (hab : a ≠ b) (h1 : t' ∈ touched 𝔾 a) (h2 : t' ∈ touched 𝔾 b) : ∃ c ∈ t, c ∈ t' := by
  obtain ⟨-, p, hp, hap⟩ := Finset.mem_filter.1 h1
  obtain ⟨-, q, hq, hbq⟩ := Finset.mem_filter.1 h2
  have adj := adj_of ht ha hb hab
  by_cases hpb : p = b
  · exact ⟨b, hb, hpb ▸ hp⟩
  by_cases hqa : q = a
  · exact ⟨a, ha, hqa ▸ hq⟩
  by_cases hpq : p = q
  · subst hpq
    exact ⟨p, mem_of_two S.sq ht ha hb hab hap.symm hbq.symm, hp⟩
  · exact (S.sq a q p b (fun h => hqa h.symm) hpb hap adj (adj_of ht' hq hp (Ne.symm hpq)) hbq.symm).elim

/-- No base with one centre and with `k = 4` at all three rays. -/
theorem not_twelve {t : Finset V} (ht : t ∈ bases 𝔾) {v u u' : V} (hv : v ∈ t) (hu : u ∈ t) (hu' : u' ∈ t)
    (huu : u ≠ u') (sv : IsShared 𝔾 v) (su : ¬IsShared 𝔾 u) (su' : ¬IsShared 𝔾 u') (zu : zz 𝔾 u ≤ 1)
    (kv : kk 𝔾 v = 4) (ku : kk 𝔾 u = 4) (ku' : kk 𝔾 u' = 4) : False := by
  have hvu : v ≠ u := by rintro rfl; exact su sv
  have hvu' : v ≠ u' := by rintro rfl; exact su' sv
  have only : ∀ c ∈ t, IsShared 𝔾 c → c = v := fun c hc sc =>
    zz_unique zu sc sv (mem_mates_of ht hu hc (by rintro rfl; exact su sc)) (mem_mates_of ht hu hv hvu)
  have sub : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → touched 𝔾 a ∩ touched 𝔾 b ⊆ basesAt (bases 𝔾) v := by
    intro a ha b hb hab t' h
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 h
    have ht' := (Finset.mem_filter.1 h1).1
    obtain ⟨c, hc, hc'⟩ := S.meets ht ht' ha hb hab h1 h2
    refine mem_basesAt.2 ⟨ht', ?_⟩
    by_cases htt : t = t'
    · exact htt ▸ hv
    · rw [← only c hc (shared_of_two ht ht' htt hc hc')]; exact hc'
  have c2 : (basesAt (bases 𝔾) v).card = 2 := by
    have := numBases_eq S.flat v; rw [ite_eq_left sv] at this; exact this
  have big : ∀ a, (touched 𝔾 a).card ≤ (touched 𝔾 a \ basesAt (bases 𝔾) v).card + 2 := fun a => by
    have := Finset.le_card_sdiff (basesAt (bases 𝔾) v) (touched 𝔾 a); omega
  have dis : ∀ a ∈ t, ∀ b ∈ t, a ≠ b →
      Disjoint (touched 𝔾 a \ basesAt (bases 𝔾) v) (touched 𝔾 b \ basesAt (bases 𝔾) v) := by
    intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro t' h1 h2
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 h1
    exact h4 (sub a ha b hb hab (Finset.mem_inter.2 ⟨h3, (Finset.mem_sdiff.1 h2).1⟩))
  have all : ((touched 𝔾 v \ basesAt (bases 𝔾) v ∪ touched 𝔾 u \ basesAt (bases 𝔾) v) ∪
      touched 𝔾 u' \ basesAt (bases 𝔾) v).card ≤ (bases 𝔾 \ basesAt (bases 𝔾) v).card := by
    refine Finset.card_le_card (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) <;>
      exact Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) subset_rfl
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨dis v hv u' hu' hvu', dis u hu u' hu' huu⟩),
    Finset.card_union_of_disjoint (dis v hv u hu hvu),
    Finset.card_sdiff_of_subset (show basesAt (bases 𝔾) v ⊆ bases 𝔾 from Finset.filter_subset _ _), S.eleven, c2] at all
  have n1 := S.touched_card v
  have n2 := S.touched_card u
  have n3 := S.touched_card u'
  rw [numBases_eq S.flat, ite_eq_left sv] at n1
  rw [numBases_eq S.flat, ite_eq_right su] at n2
  rw [numBases_eq S.flat, ite_eq_right su'] at n3
  have := big v; have := big u; have := big u'
  omega

/-- **Part 2.** Four centres, no extra pair among them, all with `k ≥ 3`, one with `k = 4`: a private ray has at most one
extra pair. -/
theorem part_two (h4 : (Sh 𝔾).card = 4) (hq : ∀ v, IsShared 𝔾 v → qq 𝔾 v = 0) (h3 : ∀ v, IsShared 𝔾 v → 3 ≤ kk 𝔾 v)
    {v : V} (hv : IsShared 𝔾 v) (hk : kk 𝔾 v = 4) : 1 ≤ lack 𝔾 := by
  by_contra hl
  have two : ∀ u, ¬IsShared 𝔾 u → 2 ≤ mm 𝔾 u := fun u hu => by
    by_contra h; exact hl (lack_one hu (by omega))
  have nop : ∀ a b, IsShared 𝔾 a → IsShared 𝔾 b → ¬Partner 𝔾 a b := fun a b ha hb h => by
    have := qq_pos h hb; have := hq a ha; omega
  -- the centres outside the bases of `v`
  set W : Finset V := {w ∈ Sh 𝔾 | w ≠ v ∧ ¬Com 𝔾 v w} with hW
  have cW : 3 ≤ W.card + zz 𝔾 v := by
    have : Sh 𝔾 ⊆ insert v (W ∪ {u ∈ mates 𝔾 v | IsShared 𝔾 u}) := by
      intro w hw
      by_cases h1 : w = v
      · simp [h1]
      · by_cases h2 : Com 𝔾 v w
        · obtain ⟨t, ht, vt, wt⟩ := h2
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨mem_mates_of ht vt wt h1, mem_Sh.1 hw⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hw, h1, h2⟩))
    have := Finset.card_le_card this
    have h1 := Finset.card_insert_le v (W ∪ {u ∈ mates 𝔾 v | IsShared 𝔾 u})
    have h2 := Finset.card_union_le W {u ∈ mates 𝔾 v | IsShared 𝔾 u}
    unfold zz; omega
  -- their targets
  have tar : ∀ w ∈ W, ∃ u, Partner 𝔾 w u ∧ Com 𝔾 v u ∧ u ≠ v ∧ ¬IsShared 𝔾 u ∧ kk 𝔾 u = 4 ∧ zz 𝔾 u ≤ 1 ∧ qq 𝔾 u ≤ 1 := by
    intro w hw
    obtain ⟨w1, w2, w3⟩ := Finset.mem_filter.1 hw
    have sw := mem_Sh.1 w1
    have ha : ¬(𝔾).Adj v w := fun h => (adj_split h).elim (nop v w hv sw) w3
    rcases S.rule_core hv sw (Ne.symm w2) w3 ha hk with ⟨u, h1, ⟨t, ht, wt, ut⟩, h2⟩ | ⟨u, h1, h2, h5⟩
    · exfalso
      have su : ¬IsShared 𝔾 u := fun su => nop v u hv su h1
      have := zz_pos sw (mem_mates_of ht ut wt h2.symm)
      have := qq_pos (partner_symm h1) hv
      have := two u su
      have := S.pair h1
      unfold kk at this hk; omega
    · have su : ¬IsShared 𝔾 u := fun su => nop w u sw su h1
      obtain ⟨t, ht, vt, ut⟩ := h2
      have := zz_pos hv (mem_mates_of ht ut vt h5.symm)
      have := qq_pos (partner_symm h1) sw
      have := two u su
      have := S.pair h1
      have := h3 w sw
      refine ⟨u, h1, ⟨t, ht, vt, ut⟩, h5, su, ?_⟩
      unfold kk at *; omega
  choose! f f1 f2 f3 f4 f5 f6 f7 using tar
  choose! g g1 g2 g3 using f2
  have inj : ∀ w ∈ W, ∀ w' ∈ W, g w = g w' → w = w' := by
    intro w hw w' hw' h
    by_contra hne
    by_cases hf : f w = f w'
    · refine hne (qq_unique (f7 w hw) (mem_Sh.1 (Finset.mem_filter.1 hw).1) (mem_Sh.1 (Finset.mem_filter.1 hw').1)
        (partner_symm (f1 w hw)) ?_)
      rw [hf]; exact partner_symm (f1 w' hw')
    · exact S.not_twelve (g1 w hw) (g2 w hw) (g3 w hw) (h ▸ g3 w' hw') hf hv (f4 w hw) (f4 w' hw') (f6 w hw) hk
        (f5 w hw) (f5 w' hw')
  have c2 : (basesAt (bases 𝔾) v).card = 2 := by
    have := numBases_eq S.flat v; rw [ite_eq_left hv] at this; exact this
  have mem : ∀ w ∈ W, g w ∈ basesAt (bases 𝔾) v := fun w hw => mem_basesAt.2 ⟨g1 w hw, g2 w hw⟩
  rcases Nat.eq_zero_or_pos (zz 𝔾 v) with hz | hz
  · have := Finset.card_le_card_of_injOn g mem (fun w hw w' hw' h => inj w hw w' hw' h)
    omega
  · obtain ⟨e, he⟩ := Finset.card_pos.1 hz
    obtain ⟨e1, e2⟩ := Finset.mem_filter.1 he
    obtain ⟨hev, t, ht, vt, et⟩ := mate_base e1
    have := Finset.card_le_card_of_injOn (t := (basesAt (bases 𝔾) v).erase t) g (fun w hw => by
      refine Finset.mem_erase.2 ⟨?_, mem w hw⟩
      rintro rfl
      exact hev (zz_unique (f6 w hw) e2 hv
        (mem_mates_of ht (g3 w hw) et (by rintro rfl; exact f4 w hw e2))
        (mem_mates_of ht (g3 w hw) vt (f3 w hw).symm))) (fun w hw w' hw' h => inj w hw w' hw' h)
    rw [Finset.card_erase_of_mem (mem_basesAt.2 ⟨ht, vt⟩), c2] at this
    have := S.mate v hv
    omega

end Eleven

end TurnsHarmonic
