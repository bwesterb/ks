import ThreeStars.System

/-!
# Three stars on thirty rays: sections 1 to 3 of 056q

`Stars x`: a `System` on exactly thirty rays with at least three rays in three bases.  Then exactly three rays, the *centres*, are in
three bases, all others are *private*.  In the numbers of `EndPrices` (`mm`: extra neighbours, `qq`: centres among them, `zz`: centres
among the mates) the table of section 1 is `k = 2 zz + mm + 2 qq`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeStars

open EndPrices
open EndpointCaps (Sh mem_Sh)
open SharedWinner (basesAt Shared)
open TurnsHarmonic (Com mem_par mate_base mem_mates_of adj_split noSq sum_adj)
open TwoThreefold (load)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- **Three rays in three bases each, on exactly thirty rays.** -/
structure Stars (x : V → E) : Prop extends System x where
  thirty : Fintype.card V = 30
  three : 3 ≤ (Finset.univ.filter fun v => numBases (orthGraph x) v = 3).card

/-- The endpoints of the *arrows*: private mates of a centre that have another centre as extra neighbour. -/
noncomputable def arrows (x : V → E) : Finset V :=
  {u | ¬IsShared (orthGraph x) u ∧ 0 < zz (orthGraph x) u ∧ 0 < qq (orthGraph x) u}

/-- `W`: the private rays in the bases of the centres. -/
noncomputable def wingRays (x : V → E) : Finset V := {u | ¬IsShared (orthGraph x) u ∧ 0 < zz (orthGraph x) u}

/-- `L`: the rays of the loose bases. -/
noncomputable def looseRays (x : V → E) : Finset V := {u | ¬IsShared (orthGraph x) u ∧ zz (orthGraph x) u = 0}

/-- The loose bases: those without a centre. -/
noncomputable def loose (x : V → E) : Finset (Finset V) := {t ∈ bases (orthGraph x) | ∀ v ∈ t, ¬IsShared (orthGraph x) v}

theorem qq_sum : ∑ v, qq 𝔾 v = ∑ v ∈ Sh 𝔾, mm 𝔾 v := by
  have e1 : ∀ v, qq 𝔾 v = ∑ u ∈ Sh 𝔾, if Partner 𝔾 v u then 1 else 0 := by
    intro v
    rw [← Finset.card_filter]
    unfold qq; congr 1; ext u; simp only [Finset.mem_filter, mem_par, mem_Sh]; tauto
  have e2 : ∀ u, mm 𝔾 u = ∑ v, if Partner 𝔾 v u then 1 else 0 := by
    intro u
    rw [← Finset.card_filter]
    unfold mm; congr 1; ext v; simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨partner_symm, partner_symm⟩
  rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_comm, Finset.sum_congr rfl fun u _ => (e2 u).symm]

theorem qq_pos_iff {v : V} : 0 < qq 𝔾 v ↔ ∃ c, Partner 𝔾 v c ∧ IsShared 𝔾 c := by
  unfold qq; rw [Finset.card_pos]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, mem_par.1 (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2⟩,
    fun ⟨c, h1, h2⟩ => ⟨c, Finset.mem_filter.2 ⟨mem_par.2 h1, h2⟩⟩⟩

theorem zz_pos_iff {v : V} : 0 < zz 𝔾 v ↔ ∃ c, c ∈ mates 𝔾 v ∧ IsShared 𝔾 c := by
  unfold zz; rw [Finset.card_pos]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, Finset.mem_filter.1 hc⟩, fun ⟨c, hc⟩ => ⟨c, Finset.mem_filter.2 hc⟩⟩

theorem com_of_mate {v u : V} (h : u ∈ mates 𝔾 v) : Com 𝔾 v u := (mate_base h).2

theorem two_mem {S : Finset V} (h : 2 ≤ S.card) (a : V) : ∃ b ∈ S, b ≠ a := Finset.exists_mem_ne h a

namespace Stars
variable (S : Stars x)
include S

theorem toSys : System x := S.toSystem

/-- 36 occurrences: exactly three rays in three bases, all others in one. -/
theorem counts : (Finset.univ.filter fun v => numBases 𝔾 v = 3).card = 3 ∧ ∀ v, numBases 𝔾 v = 1 ∨ numBases 𝔾 v = 3 := by
  have h36 : ∑ v, numBases 𝔾 v = 36 := by
    rw [sum_numBases, Finset.sum_congr rfl (g := fun _ => 3) fun t ht => by
      simp [(mem_bases.1 ht).card_eq], Finset.sum_const, S.card_bases]; rfl
  have h30 : ∑ v : V, 1 = 30 := by simp [S.thirty]
  have h1 : ∀ v, 1 + (numBases 𝔾 v - 1) = numBases 𝔾 v := fun v => by have := S.one_le v; omega
  have h2 : ∑ v, (numBases 𝔾 v - 1) = 6 := by
    have := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => h1 v
    rw [Finset.sum_add_distrib, h30, h36] at this; omega
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun v => numBases 𝔾 v = 3)] at h2
  rw [Finset.sum_congr rfl (g := fun _ => 2) fun v hv => by rw [(Finset.mem_filter.1 hv).2], Finset.sum_const,
    smul_eq_mul] at h2
  have h3 := S.three
  refine ⟨by omega, fun v => ?_⟩
  by_cases h : numBases 𝔾 v = 3
  · exact Or.inr h
  · have h4 : ∑ v with ¬numBases 𝔾 v = 3, (numBases 𝔾 v - 1) = 0 := by omega
    have := Finset.sum_eq_zero_iff.1 h4 v (by simp [h])
    have := S.one_le v
    omega

theorem shared_iff {v : V} : IsShared 𝔾 v ↔ numBases 𝔾 v = 3 := by
  have : IsShared 𝔾 v ↔ 2 ≤ numBases 𝔾 v := Iff.rfl
  rw [this]; rcases S.counts.2 v with h | h <;> omega

theorem priv_iff {v : V} : ¬IsShared 𝔾 v ↔ numBases 𝔾 v = 1 := by
  rw [S.shared_iff]; rcases S.counts.2 v with h | h <;> omega

theorem card_Sh : (Sh 𝔾).card = 3 := by
  rw [← S.counts.1]; congr 1; ext v; rw [mem_Sh, S.shared_iff]; simp

theorem apart' {v w : V} (hv : IsShared 𝔾 v) (hw : IsShared 𝔾 w) : ¬(𝔾).Adj v w :=
  S.apart v w (S.shared_iff.1 hv) (S.shared_iff.1 hw)

theorem not_com' {v w : V} (hv : IsShared 𝔾 v) (hw : IsShared 𝔾 w) (h : v ≠ w) : ¬Com 𝔾 v w := fun ⟨_, ht, a, b⟩ =>
  S.apart' hv hw (adj_of ht a b h)

theorem card_private : (Finset.univ.filter fun v => ¬IsShared 𝔾 v).card = 27 := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (IsShared 𝔾)
  have h : (Finset.univ.filter (IsShared 𝔾)).card = 3 := S.card_Sh
  rw [h, Finset.card_univ, S.thirty] at this; omega

/-- **The table of section 1**: `k = 2 zz + mm + 2 qq`. -/
theorem load_eq (v : V) : load 𝔾 v = 2 * zz 𝔾 v + mm 𝔾 v + 2 * qq 𝔾 v := by
  have h1 : ∀ u, numBases 𝔾 u = 1 + 2 * if IsShared 𝔾 u then 1 else 0 := fun u => by
    split_ifs with h
    · rw [S.shared_iff.1 h]
    · rw [S.priv_iff.1 h]
  rw [load_split, Finset.sum_congr rfl fun u _ => h1 u,
    Finset.sum_congr rfl fun u _ => show numBases 𝔾 u - 1 = 2 * if IsShared 𝔾 u then 1 else 0 by rw [h1 u]; omega,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, Finset.sum_const]
  unfold zz mm qq; simp only [smul_eq_mul, mul_one]; omega

theorem zz_centre {v : V} (h : IsShared 𝔾 v) : zz 𝔾 v = 0 := by
  by_contra hn
  obtain ⟨c, h1, h2⟩ := zz_pos_iff.1 (Nat.pos_of_ne_zero hn)
  exact S.not_com' h h2 (mate_base h1).1.symm (com_of_mate h1)

theorem qq_centre {v : V} (h : IsShared 𝔾 v) : qq 𝔾 v = 0 := by
  by_contra hn
  obtain ⟨c, h1, h2⟩ := qq_pos_iff.1 (Nat.pos_of_ne_zero hn)
  exact S.apart' h h2 h1.1

/-- A base has at most one centre. -/
theorem one_centre {t : Finset V} (ht : t ∈ bases 𝔾) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (sa : IsShared 𝔾 a)
    (sb : IsShared 𝔾 b) : a = b := by
  by_contra h; exact S.apart' sa sb (adj_of ht ha hb h)

/-- A private ray sees one base only. -/
theorem same_base {v : V} (h : ¬IsShared 𝔾 v) {t t' : Finset V} (ht : t ∈ bases 𝔾) (ht' : t' ∈ bases 𝔾) (hv : v ∈ t)
    (hv' : v ∈ t') : t = t' := base_private (S.priv_iff.1 h) ht ht' hv hv'

theorem mate_unique {v a b : V} (h : ¬IsShared 𝔾 v) (sa : IsShared 𝔾 a) (sb : IsShared 𝔾 b) (ha : Com 𝔾 v a)
    (hb : Com 𝔾 v b) : a = b := by
  obtain ⟨t, t1, t2, t3⟩ := ha
  obtain ⟨s, s1, s2, s3⟩ := hb
  obtain rfl := S.same_base h t1 s1 t2 s2
  exact S.one_centre t1 t3 s3 sa sb

theorem zz_le (v : V) : zz 𝔾 v ≤ 1 := by
  by_cases h : IsShared 𝔾 v
  · rw [S.zz_centre h]; omega
  · refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
    exact S.mate_unique h a2 b2 (com_of_mate a1) (com_of_mate b1)

theorem centre_ge {v : V} (h : IsShared 𝔾 v) : 2 ≤ mm 𝔾 v := by
  have h1 := S.two_le (S.shared_iff.1 h)
  have h2 : (mates 𝔾 v).filter (fun u => numBases 𝔾 u ≠ 1) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun u hu hn => ?_
    have := S.zz_centre h
    have : 0 < zz 𝔾 v := zz_pos_iff.2 ⟨u, hu, by by_contra h'; exact hn (S.priv_iff.1 h')⟩
    omega
  rw [h2] at h1; simpa using h1

theorem load_centre {v : V} (h : IsShared 𝔾 v) : load 𝔾 v = mm 𝔾 v := by
  rw [S.load_eq, S.zz_centre h, S.qq_centre h]; omega

theorem centre_le {v : V} (h : IsShared 𝔾 v) : mm 𝔾 v ≤ 4 := by
  have := S.load1 v
  rw [S.load_centre h, S.shared_iff.1 h] at this; omega

theorem load_private {v : V} (h : ¬IsShared 𝔾 v) : 2 * zz 𝔾 v + mm 𝔾 v + 2 * qq 𝔾 v ≤ 6 := by
  have := S.load1 v
  rw [S.load_eq, S.priv_iff.1 h] at this; omega

theorem pair {v u : V} (h : Partner 𝔾 v u) :
    (2 * zz 𝔾 v + mm 𝔾 v + 2 * qq 𝔾 v) + (2 * zz 𝔾 u + mm 𝔾 u + 2 * qq 𝔾 u) ≤ 8 := by
  have := S.load2 h; rwa [S.load_eq, S.load_eq] at this

theorem mm_ge {v : V} (h : ¬IsShared 𝔾 v) : 1 ≤ mm 𝔾 v := S.mm_pos (S.priv_iff.1 h)

/-- The wing `{y, u, v}` of a private mate `u` of a centre. -/
theorem wing {u : V} (hu : ¬IsShared 𝔾 u) (hz : 0 < zz 𝔾 u) : ∃ y v, IsShared 𝔾 y ∧ ¬IsShared 𝔾 v ∧ (𝔾).Adj y u ∧
    (𝔾).Adj y v ∧ (𝔾).Adj u v ∧ ({y, u, v} : Finset V) ∈ bases 𝔾 := by
  obtain ⟨y, h1, h2⟩ := zz_pos_iff.1 hz
  obtain ⟨hne, t, ht, ut, yt⟩ := mate_base h1
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := tri_mem (mem_bases.1 ht) yt
  have key : ∀ a, (𝔾).Adj y a → ¬IsShared 𝔾 a := fun a ha hs => S.apart' h2 hs ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ut
  rcases ut with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨y, q, h2, key q hq, hp, hq, hpq, ht⟩
  · exact ⟨y, p, h2, key p hp, hq, hp, hpq.symm, by rwa [Finset.pair_comm u p]⟩

/-- **The untouched bases at a wing** `(y, u, v)`, in the form `9 - k(y) - t(u) - t(v) ≥ 0`, `≥ 2` if `m(u) = 1`, `≥ 3` if also
`m(v) = 1`. -/
theorem wing_count {y u v : V} (hy : IsShared 𝔾 y) (hu : ¬IsShared 𝔾 u) (hv : ¬IsShared 𝔾 v) (yu : (𝔾).Adj y u)
    (yv : (𝔾).Adj y v) (uv : (𝔾).Adj u v) :
    zz 𝔾 u = 1 ∧ zz 𝔾 v = 1 ∧
    mm 𝔾 y + (mm 𝔾 u + 2 * qq 𝔾 u) + (mm 𝔾 v + 2 * qq 𝔾 v) ≤ 9 ∧
    (mm 𝔾 u ≤ 1 → mm 𝔾 y + (mm 𝔾 u + 2 * qq 𝔾 u) + (mm 𝔾 v + 2 * qq 𝔾 v) ≤ 7) ∧
    (mm 𝔾 u ≤ 1 → mm 𝔾 v ≤ 1 → mm 𝔾 y + (mm 𝔾 u + 2 * qq 𝔾 u) + (mm 𝔾 v + 2 * qq 𝔾 v) ≤ 6) := by
  have hF : ({y, u, v} : Finset V) ∈ bases 𝔾 := base_of yu yv uv
  have z1 : zz 𝔾 u = 1 := le_antisymm (S.zz_le u) (zz_pos_iff.2 ⟨y, mem_mates_of hF (by simp) (by simp) yu.ne, hy⟩)
  have z2 : zz 𝔾 v = 1 := le_antisymm (S.zz_le v) (zz_pos_iff.2 ⟨y, mem_mates_of hF (by simp) (by simp) yv.ne, hy⟩)
  have h0 := away_count S.sq yu yv uv
  rw [S.card_bases, S.shared_iff.1 hy, S.priv_iff.1 hu, S.priv_iff.1 hv, S.load_centre hy, S.load_eq u, S.load_eq v, z1, z2] at h0
  refine ⟨z1, z2, by omega, fun m1 => ?_, fun m1 m2 => ?_⟩
  · have := (S.rule_B yu.symm uv yv (S.priv_iff.1 hu) m1).1
    rw [S.shared_iff.1 hy, S.priv_iff.1 hv, S.load_centre hy, S.load_eq u, S.load_eq v, z1, z2] at this
    omega
  · have := (S.rule_B uv yu.symm yv.symm (S.priv_iff.1 hu) m1).2 (S.priv_iff.1 hv) m2
    rw [S.shared_iff.1 hy, S.priv_iff.1 hv, S.load_centre hy, S.load_eq u, S.load_eq v, z1, z2] at this
    omega

/-! ### Section 2: arrows -/

/-- There is a centre other than `a` and `b`. -/
theorem third_centre (a b : V) : ∃ z, IsShared 𝔾 z ∧ z ≠ a ∧ z ≠ b := by
  obtain ⟨z, hz, h⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := Sh 𝔾)
    (by rw [S.card_Sh]; exact lt_of_le_of_lt Finset.card_le_two (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  exact ⟨z, mem_Sh.1 hz, h⟩

/-- **Every arrow has `m(u) = 1` and `k(y) = 2`**; and `q(u) = 1`. -/
theorem arrow {u y : V} (hu : ¬IsShared 𝔾 u) (hq : 0 < qq 𝔾 u) (hy : IsShared 𝔾 y) (hc : Com 𝔾 u y) :
    mm 𝔾 u = 1 ∧ qq 𝔾 u = 1 ∧ zz 𝔾 u = 1 ∧ mm 𝔾 y = 2 := by
  have hz : 0 < zz 𝔾 u := by
    obtain ⟨t, h1, h2, h3⟩ := hc
    exact zz_pos_iff.2 ⟨y, mem_mates_of h1 h2 h3 (by rintro rfl; exact hu hy), hy⟩
  obtain ⟨y', v, hy', hv, yu, yv, uv, hF⟩ := S.wing hu hz
  obtain rfl := S.mate_unique hu hy hy' hc ⟨_, hF, by simp, by simp⟩
  obtain ⟨z1, z2, g0, g1, g2⟩ := S.wing_count hy hu hv yu yv uv
  obtain ⟨c, hc1, hc2⟩ := qq_pos_iff.1 hq
  have k1 := S.load_private hu
  have k2 := S.pair (partner_symm hc1)
  rw [S.zz_centre hc2, S.qq_centre hc2] at k2
  have c2 := S.centre_ge hc2
  have y2 := S.centre_ge hy
  have mq := qq_le (G := 𝔾) u
  have mv := S.mm_ge hv
  have q1 : qq 𝔾 u = 1 := by omega
  have onF : ∀ a, Com 𝔾 u a → a = y ∨ a = u ∨ a = v := by
    rintro a ⟨t, h1, h2, h3⟩
    obtain rfl := S.same_base hu h1 hF h2 (by simp)
    simpa using h3
  have qv : ∀ z, IsShared 𝔾 z → z ≠ y → (𝔾).Adj z v → 0 < qq 𝔾 v := by
    intro z hz hzy o
    refine qq_pos_iff.2 ⟨z, partner_iff.2 ⟨o.symm, ?_⟩, hz⟩
    intro h
    exact hzy (S.mate_unique hv hz hy h ⟨_, hF, by simp, by simp⟩)
  have m1 : mm 𝔾 u = 1 := by
    by_contra hm
    have m2 : mm 𝔾 u = 2 := by have := S.mm_ge hu; omega
    -- the other extra neighbour
    obtain ⟨w, hw, hwc⟩ := two_mem (S := partners 𝔾 u) (by unfold mm at m2; omega) c
    have hw := mem_par.1 hw
    have two : ∀ a, Partner 𝔾 u a → a = c ∨ a = w := by
      intro a ha
      by_contra hn; push Not at hn
      have : ({a, c, w} : Finset V) ⊆ partners 𝔾 u := by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        exacts [mem_par.2 ha, mem_par.2 hc1, mem_par.2 hw]
      have := Finset.card_le_card this
      rw [Finset.card_insert_of_notMem (by simp [hn]), Finset.card_pair hwc.symm] at this
      unfold mm at m2; omega
    have pw : ¬IsShared 𝔾 w := by
      intro hs
      have : ({c, w} : Finset V) ⊆ (partners 𝔾 u).filter (IsShared 𝔾) := by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        exacts [Finset.mem_filter.2 ⟨mem_par.2 hc1, hc2⟩, Finset.mem_filter.2 ⟨mem_par.2 hw, hs⟩]
      have := Finset.card_le_card this
      rw [Finset.card_pair hwc.symm] at this
      have : 2 ≤ qq 𝔾 u := this
      omega
    have zw : zz 𝔾 w = 0 := by have := S.pair hw; have := S.mm_ge pw; omega
    obtain ⟨z, hz, zy, zc⟩ := S.third_centre y c
    have zu : u ≠ z := by rintro rfl; exact hu hz
    rcases S.rule_V (v := u) (z := z) (by rw [S.load_eq, S.priv_iff.1 hu]; omega) (S.shared_iff.1 hz) zu with
      h | ⟨a, h1, h2, h3⟩ | ⟨a, h1, h2, h3⟩
    · rcases adj_split h with h | h
      · rcases two z h with rfl | rfl
        exacts [zc rfl, pw hz]
      · exact zy (S.mate_unique hu hz hy h hc)
    · rcases adj_split h1 with h | h
      · rcases two a h with rfl | rfl
        · exact S.not_com' hz hc2 h3.symm h2
        · obtain ⟨t, t1, t2, t3⟩ := h2
          have : 0 < zz 𝔾 a := zz_pos_iff.2 ⟨z, mem_mates_of t1 t3 t2 h3.symm, hz⟩
          omega
      · rcases onF a h with rfl | rfl | rfl
        · exact S.not_com' hz hy h3.symm h2
        · exact h1.ne rfl
        · exact zy (S.mate_unique hv hz hy (com_symm h2) ⟨_, hF, by simp, by simp⟩)
    · rcases onF a h2 with rfl | rfl | rfl
      · exact S.apart' hz hy h1
      · exact h3 rfl
      · have := qv z hz zy h1
        obtain ⟨-, -, -, g3, -⟩ := S.wing_count hy hv hu yv yu uv.symm
        have := g3 (by omega)
        omega
  refine ⟨m1, q1, z1, ?_⟩
  by_contra hne
  have := g1 m1.le
  have := g2 m1.le (by omega)
  omega

/-- An extra neighbour of a centre in a base with another centre is an arrow. -/
theorem arrow_of {c a z : V} (hc : IsShared 𝔾 c) (hz : IsShared 𝔾 z) (hcz : c ≠ z) (h1 : (𝔾).Adj c a) (h2 : Com 𝔾 z a)
    (h3 : a ≠ z) : ¬IsShared 𝔾 a ∧ Partner 𝔾 c a ∧ 0 < qq 𝔾 a := by
  have ha : ¬IsShared 𝔾 a := fun h => S.not_com' hz h h3.symm h2
  have hp : Partner 𝔾 c a := by
    refine partner_iff.2 ⟨h1, fun h => hcz (S.mate_unique ha hc hz (com_symm h) (com_symm h2))⟩
  exact ⟨ha, hp, qq_pos_iff.2 ⟨c, partner_symm hp, hc⟩⟩

/-- **No centre has `k = 4`.** -/
theorem centre_le3 {c : V} (hc : IsShared 𝔾 c) : mm 𝔾 c ≤ 3 := by
  by_contra h4
  have h4 : mm 𝔾 c = 4 := by have := S.centre_le hc; omega
  obtain ⟨z, hz, zc, -⟩ := S.third_centre c c
  rcases S.rule_V (v := c) (z := z) (by rw [S.load_centre hc, h4, S.shared_iff.1 hc]; omega) (S.shared_iff.1 hz) zc.symm with
    h | ⟨a, h1, h2, h3⟩ | ⟨a, h1, h2, h3⟩
  · exact S.apart' hc hz h
  · obtain ⟨a1, a2, a3⟩ := S.arrow_of hc hz zc.symm h1 h2 h3
    obtain ⟨m1, q1, z1, -⟩ := S.arrow a1 a3 hz (com_symm h2)
    have := S.pair a2
    rw [S.zz_centre hc, S.qq_centre hc] at this; omega
  · obtain ⟨a1, a2, a3⟩ := S.arrow_of hz hc zc h1 h2 h3
    have := (S.arrow a1 a3 hc (com_symm h2)).2.2.2
    omega

/-- **A centre with `k = 3` sends an arrow to each other centre.** -/
theorem sends {c z : V} (hc : IsShared 𝔾 c) (h3 : mm 𝔾 c = 3) (hz : IsShared 𝔾 z) (hcz : c ≠ z) :
    ∃ a, a ∈ arrows x ∧ Partner 𝔾 c a ∧ Com 𝔾 z a := by
  rcases S.rule_V (v := c) (z := z) (by rw [S.load_centre hc, h3, S.shared_iff.1 hc]) (S.shared_iff.1 hz) hcz with
    h | ⟨a, h1, h2, h3'⟩ | ⟨a, h1, h2, h3'⟩
  · exact absurd h (S.apart' hc hz)
  · obtain ⟨a1, a2, a3⟩ := S.arrow_of hc hz hcz h1 h2 h3'
    refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, a1, ?_, a3⟩, a2, h2⟩
    have := (S.arrow a1 a3 hz (com_symm h2)).2.2.1; omega
  · obtain ⟨a1, a2, a3⟩ := S.arrow_of hz hc hcz.symm h1 h2 h3'
    have := (S.arrow a1 a3 hc (com_symm h2)).2.2.2
    omega

theorem arrow_mem {u : V} (h : u ∈ arrows x) : ¬IsShared 𝔾 u ∧ mm 𝔾 u = 1 ∧ qq 𝔾 u = 1 ∧ zz 𝔾 u = 1 := by
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 h
  obtain ⟨y, y1, y2⟩ := zz_pos_iff.1 h2
  obtain ⟨a, b, c, -⟩ := S.arrow h1 h3 y2 (com_of_mate y1)
  exact ⟨h1, a, b, c⟩

/-- **At most three arrows**: an arrow is the common perpendicular of its two centres. -/
theorem arrows_le : (arrows x).card ≤ 3 := by
  have h3 : ((Sh 𝔾).powersetCard 2).card = 3 := by rw [Finset.card_powersetCard, S.card_Sh]; rfl
  rw [← h3]
  have key : ∀ u ∈ arrows x, ∃ c y, IsShared 𝔾 c ∧ IsShared 𝔾 y ∧ c ≠ y ∧ (𝔾).Adj u c ∧ (𝔾).Adj u y := by
    intro u hu
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hu
    obtain ⟨y, y1, y2⟩ := zz_pos_iff.1 h2
    obtain ⟨c, c1, c2⟩ := qq_pos_iff.1 h3
    obtain ⟨t, t1, t2, t3⟩ := com_of_mate y1
    exact ⟨c, y, c2, y2, by rintro rfl; exact not_com c1 ⟨t, t1, t2, t3⟩, c1.1, adj_of t1 t2 t3 (mate_base y1).1.symm⟩
  choose! f g f1 f2 f3 f4 f5 using key
  refine Finset.card_le_card_of_injOn (fun u => {f u, g u}) (fun u hu => ?_) fun u hu v hv h => ?_
  · refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨fun a ha => ?_, Finset.card_pair (f3 u hu)⟩)
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    exacts [mem_Sh.2 (f1 u hu), mem_Sh.2 (f2 u hu)]
  · by_contra hne
    have h : ({f u, g u} : Finset V) = {f v, g v} := h
    have m : ∀ a ∈ ({f v, g v} : Finset V), (𝔾).Adj v a := by
      intro a ha
      rw [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [f4 v hv, f5 v hv]
    exact S.sq u v (f u) (g u) hne (f3 u hu) (f4 u hu) (f5 u hu) (m _ (h ▸ by simp)) (m _ (h ▸ by simp))

/-- The arrows sent by `c`. -/
theorem sent_sum : ∑ c ∈ Sh 𝔾, ((arrows x).filter fun u => Partner 𝔾 c u).card ≤ (arrows x).card := by
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.2 fun c _ => Finset.filter_subset _ _)
  · intro c hc d hd hcd
    rw [Function.onFun, Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, h5⟩ := Finset.mem_filter.1 h2
    refine hcd (Finset.card_le_one.1 (S.arrow_mem h3).2.2.1.le c ?_ d ?_)
    · exact Finset.mem_filter.2 ⟨mem_par.2 (partner_symm h4), mem_Sh.1 hc⟩
    · exact Finset.mem_filter.2 ⟨mem_par.2 (partner_symm h5), mem_Sh.1 hd⟩

theorem sent_ge {c : V} (hc : IsShared 𝔾 c) : 2 * mm 𝔾 c ≤ ((arrows x).filter fun u => Partner 𝔾 c u).card + 4 := by
  have h2 := S.centre_ge hc
  have h3 := S.centre_le3 hc
  by_cases h : mm 𝔾 c = 2
  · omega
  have h3 : mm 𝔾 c = 3 := by omega
  obtain ⟨z, hz, zc, -⟩ := S.third_centre c c
  obtain ⟨w, hw, wc, wz⟩ := S.third_centre c z
  obtain ⟨a, a1, a2, a3⟩ := S.sends hc h3 hz zc.symm
  obtain ⟨b, b1, b2, b3⟩ := S.sends hc h3 hw wc.symm
  have hab : a ≠ b := by
    rintro rfl
    exact wz (S.mate_unique (S.arrow_mem a1).1 hw hz (com_symm b3) (com_symm a3))
  have : ({a, b} : Finset V) ⊆ (arrows x).filter fun u => Partner 𝔾 c u := by
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    exacts [Finset.mem_filter.2 ⟨a1, a2⟩, Finset.mem_filter.2 ⟨b1, b2⟩]
  have := Finset.card_le_card this
  rw [Finset.card_pair hab] at this; omega

/-- **(1)**, first half: `2 (M - 6) ≤ A`.  (`A ≤ 3`: `arrows_le`; `d ≥ A`: `ones_ge`.) -/
theorem ineq_one : 2 * ∑ c ∈ Sh 𝔾, mm 𝔾 c ≤ (arrows x).card + 12 := by
  have h := Finset.sum_le_sum fun c (hc : c ∈ Sh 𝔾) => S.sent_ge (mem_Sh.1 hc)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, S.card_Sh, smul_eq_mul] at h
  have := S.sent_sum
  omega

theorem M_ge : 6 ≤ ∑ c ∈ Sh 𝔾, mm 𝔾 c := by
  have h := Finset.card_nsmul_le_sum (Sh 𝔾) (mm 𝔾) 2 fun c hc => S.centre_ge (mem_Sh.1 hc)
  rwa [S.card_Sh] at h

/-! ### Section 3 -/

/-- Three loose bases. -/
theorem card_loose : (loose x).card = 3 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := bases 𝔾) (fun t => ∀ v ∈ t, ¬IsShared 𝔾 v)
  have h2 : {t ∈ bases 𝔾 | ¬∀ v ∈ t, ¬IsShared 𝔾 v} = (Sh 𝔾).biUnion fun c => basesAt (bases 𝔾) c := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_biUnion, mem_basesAt, mem_Sh]
    push Not
    exact ⟨fun ⟨a, c, b, d⟩ => ⟨c, d, a, b⟩, fun ⟨c, d, a, b⟩ => ⟨a, c, b, d⟩⟩
  rw [h2, Finset.card_biUnion, Finset.sum_congr rfl fun c hc =>
      show (basesAt (bases 𝔾) c).card = 3 from S.shared_iff.1 (mem_Sh.1 hc), Finset.sum_const, S.card_Sh, S.card_bases] at h1
  · have : (loose x).card = {t ∈ bases 𝔾 | ∀ v ∈ t, ¬IsShared 𝔾 v}.card := rfl
    rw [this]; simp only [smul_eq_mul] at h1; omega
  · intro c hc d hd hcd
    rw [Function.onFun, Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨t1, t2⟩ := mem_basesAt.1 h1
    exact hcd (S.one_centre t1 t2 (mem_basesAt.1 h2).2 (mem_Sh.1 hc) (mem_Sh.1 hd))

/-- Eighteen private rays in the bases of the centres. -/
theorem card_wingRays : (wingRays x).card = 18 := by
  have e : wingRays x = (Sh 𝔾).biUnion fun c => mates 𝔾 c := by
    ext u
    simp only [wingRays, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, mem_Sh]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨y, y1, y2⟩ := zz_pos_iff.1 h2
      obtain ⟨hne, t, t1, t2, t3⟩ := mate_base y1
      exact ⟨y, y2, mem_mates_of t1 t3 t2 hne.symm⟩
    · rintro ⟨y, y1, y2⟩
      obtain ⟨hne, t, t1, t2, t3⟩ := mate_base y2
      exact ⟨fun h => S.not_com' y1 h hne.symm ⟨t, t1, t2, t3⟩, zz_pos_iff.2 ⟨y, mem_mates_of t1 t3 t2 hne.symm, y1⟩⟩
  rw [e, Finset.card_biUnion, Finset.sum_congr rfl (g := fun _ => 6) fun c hc => by
    rw [card_mates S.sq, S.shared_iff.1 (mem_Sh.1 hc)], Finset.sum_const, S.card_Sh]; · rfl
  intro c hc d hd hcd
  have hc := mem_Sh.1 hc
  have hd := mem_Sh.1 hd
  rw [Function.onFun, Finset.disjoint_left]
  intro u h1 h2
  have hu : ¬IsShared 𝔾 u := fun h => S.not_com' hc h (mate_base h1).1.symm (com_of_mate h1)
  exact hcd (S.mate_unique hu hc hd (com_symm (com_of_mate h1)) (com_symm (com_of_mate h2)))

/-- The base of a ray of `L` is loose. -/
theorem loose_base {v : V} (hv : v ∈ looseRays x) {t : Finset V} (ht : t ∈ bases 𝔾) (hvt : v ∈ t) : t ∈ loose x := by
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hv
  refine Finset.mem_filter.2 ⟨ht, fun c hc hs => ?_⟩
  have : 0 < zz 𝔾 v := zz_pos_iff.2 ⟨c, mem_mates_of ht hvt hc (by rintro rfl; exact h1 hs), hs⟩
  omega

theorem mem_loose {v : V} {t : Finset V} (ht : t ∈ loose x) (hvt : v ∈ t) : v ∈ looseRays x := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h2 v hvt, ?_⟩
  by_contra hn
  obtain ⟨c, c1, c2⟩ := zz_pos_iff.1 (Nat.pos_of_ne_zero hn)
  obtain ⟨-, s, s1, s2, s3⟩ := mate_base c1
  exact h2 c (S.same_base (h2 v hvt) s1 h1 s2 hvt ▸ s3) c2

/-- **The contacts of the loose bases**: `∑_L (m + 2 q) ≤ 33`.  A loose base touches each of the eleven other bases at most once. -/
theorem loose_sum : ∑ v ∈ looseRays x, (mm 𝔾 v + 2 * qq 𝔾 v) ≤ 33 := by
  have e : looseRays x = (loose x).biUnion id := by
    ext v
    simp only [Finset.mem_biUnion, id]
    constructor
    · intro hv
      obtain ⟨t, ht, hvt⟩ := S.covered v
      exact ⟨t, S.loose_base hv ht hvt, hvt⟩
    · rintro ⟨t, ht, hvt⟩; exact S.mem_loose ht hvt
  rw [e, Finset.sum_biUnion]
  · refine (Finset.sum_le_card_nsmul _ _ 11 fun t ht => ?_).trans (by rw [S.card_loose]; norm_num)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 h1)
    have hc := away_count S.sq pq pr qr
    have hl : ∀ a ∈ ({p, q, r} : Finset V), load 𝔾 a = mm 𝔾 a + 2 * qq 𝔾 a := fun a ha => by
      rw [S.load_eq, (Finset.mem_filter.1 (S.mem_loose ht ha)).2.2]; omega
    have hn : ∀ a ∈ ({p, q, r} : Finset V), numBases 𝔾 a = 1 := fun a ha => S.priv_iff.1 (h2 a ha)
    rw [S.card_bases, hl p (by simp), hl q (by simp), hl r (by simp), hn p (by simp), hn q (by simp), hn r (by simp)] at hc
    simp only [id]
    rw [Finset.sum_insert (by simp [pq.ne, pr.ne]), Finset.sum_insert (by simp [qr.ne]), Finset.sum_singleton]
    omega
  · intro t ht s hs hts
    rw [Function.onFun, Finset.disjoint_left]
    intro v h1 h2
    exact hts (S.same_base ((Finset.mem_filter.1 ht).2 v h1) (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 hs).1 h1 h2)

/-- The extra neighbours of `u` in loose bases: one at most in each. -/
theorem loose_nbrs (u : V) : ((partners 𝔾 u).filter fun a => a ∈ looseRays x).card ≤
    ((loose x).filter fun t => t ∈ touched 𝔾 u ∧ u ∉ t).card := by
  have ex : ∀ a, ∃ t, t ∈ bases 𝔾 ∧ a ∈ t := fun a => S.covered a
  choose b b1 b2 using ex
  refine Finset.card_le_card_of_injOn b (fun a ha => ?_) fun a ha a' ha' h => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    have h1 := mem_par.1 h1
    exact Finset.mem_filter.2 ⟨S.loose_base h2 (b1 a) (b2 a), Finset.mem_filter.2 ⟨b1 a, a, b2 a, h1.1⟩,
      fun h => not_com h1 ⟨_, b1 a, h, b2 a⟩⟩
  · by_contra hne
    have h1 := mem_par.1 (Finset.mem_filter.1 ha).1
    have h2 := mem_par.1 (Finset.mem_filter.1 ha').1
    have : u ∈ b a := mem_of_two S.sq (b1 a) (b2 a) (by rw [h]; exact b2 a') hne h1.1 h2.1
    exact not_com h1 ⟨_, b1 a, this, b2 a⟩

/-- **A ray of `W` with three extra neighbours**: it touches all loose bases, and its centre `y` has arrows only. -/
theorem big {u y : V} (hu : ¬IsShared 𝔾 u) (hy : IsShared 𝔾 y) (hc : Com 𝔾 u y) (h3 : 3 ≤ mm 𝔾 u) :
    mm 𝔾 u = 3 ∧ (∀ t ∈ loose x, t ∈ touched 𝔾 u) ∧ 2 ≤ ((arrows x).filter fun a => Partner 𝔾 y a).card := by
  have huy : u ≠ y := by rintro rfl; exact hu hy
  obtain ⟨F, hF, uF, yF⟩ := hc
  have hyu : (𝔾).Adj u y := adj_of hF uF yF huy
  have hz : 0 < zz 𝔾 u := zz_pos_iff.2 ⟨y, mem_mates_of hF uF yF huy.symm, hy⟩
  have q0 : qq 𝔾 u = 0 := by
    by_contra hq
    have := (S.arrow hu (Nat.pos_of_ne_zero hq) hy ⟨F, hF, uF, yF⟩).1; omega
  have inL : ∀ a, Partner 𝔾 u a → a ∈ looseRays x := by
    intro a ha
    have pa : ¬IsShared 𝔾 a := fun h => by have := qq_pos_iff.2 ⟨a, ha, h⟩; omega
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, pa, ?_⟩
    by_contra hn
    have := S.pair ha
    have := S.mm_ge pa
    exact S.no_target (S.priv_iff.1 pa) (by omega) (partner_symm ha) (S.shared_iff.1 hy) hyu
  have e : (partners 𝔾 u).filter (fun a => a ∈ looseRays x) = partners 𝔾 u :=
    Finset.filter_true_of_mem fun a ha => inL a (mem_par.1 ha)
  have h1 := S.loose_nbrs u
  rw [e] at h1
  have h2 := Finset.card_filter_le (loose x) fun t => t ∈ touched 𝔾 u ∧ u ∉ t
  rw [S.card_loose] at h2
  have m3 : mm 𝔾 u = 3 := by unfold mm at *; omega
  have h4 : (loose x).filter (fun t => t ∈ touched 𝔾 u ∧ u ∉ t) = loose x :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [S.card_loose]; unfold mm at m3; omega)
  have tl : ∀ t ∈ loose x, t ∈ touched 𝔾 u := fun t ht => by
    rw [← h4] at ht; exact (Finset.mem_filter.1 ht).2.1
  refine ⟨m3, tl, (S.centre_ge hy).trans (Finset.card_le_card fun a ha => ?_)⟩
  have hap := mem_par.1 ha
  have pa : ¬IsShared 𝔾 a := fun h => S.apart' hy h hap.1
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, pa, Nat.pos_of_ne_zero fun h0 => ?_,
    qq_pos_iff.2 ⟨y, partner_symm hap, hy⟩⟩, hap⟩
  -- `a` in a loose base: two contacts of `F` with it
  obtain ⟨t, ht, hat⟩ := S.covered a
  have hl := S.loose_base (Finset.mem_filter.2 ⟨Finset.mem_univ _, pa, h0⟩) ht hat
  obtain ⟨c, c1, c2⟩ := meets S.sq hF yF uF huy.symm (Finset.mem_filter.2 ⟨ht, a, hat, hap.1⟩) (tl t hl)
  have pc := (Finset.mem_filter.1 hl).2 c c2
  have := S.same_base pc hF ht c1 c2
  exact (Finset.mem_filter.1 hl).2 y (this ▸ yF) hy

/-- At most three rays of `W` have three extra neighbours. -/
theorem big_le : ((wingRays x).filter fun u => 3 ≤ mm 𝔾 u).card ≤ 3 := by
  by_contra hlt
  push Not at hlt
  have ex : ∀ u ∈ (wingRays x).filter (fun u => 3 ≤ mm 𝔾 u), ∃ y F, IsShared 𝔾 y ∧ F ∈ bases 𝔾 ∧ u ∈ F ∧ y ∈ F := by
    intro u hu
    obtain ⟨y, y1, y2⟩ := zz_pos_iff.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2.2
    obtain ⟨F, h1, h2, h3⟩ := com_of_mate y1
    exact ⟨y, F, y2, h1, h2, h3⟩
  choose! f F f1 f2 f3 f4 using ex
  have pu : ∀ u ∈ (wingRays x).filter (fun u => 3 ≤ mm 𝔾 u), ¬IsShared 𝔾 u := fun u hu =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2.1
  have hb : ∀ u ∈ (wingRays x).filter (fun u => 3 ≤ mm 𝔾 u), _ := fun u hu =>
    S.big (pu u hu) (f1 u hu) ⟨F u, f2 u hu, f3 u hu, f4 u hu⟩ (Finset.mem_filter.1 hu).2
  -- one centre only
  have one : ∀ u ∈ (wingRays x).filter (fun u => 3 ≤ mm 𝔾 u), ∀ w ∈ (wingRays x).filter (fun u => 3 ≤ mm 𝔾 u), f u = f w := by
    intro u hu w hw
    by_contra hne
    have h1 := (hb u hu).2.2
    have h2 := (hb w hw).2.2
    have h3 := Finset.sum_le_sum_of_subset (f := fun c => ((arrows x).filter fun a => Partner 𝔾 c a).card)
      (s := {f u, f w}) (t := Sh 𝔾) (by
        intro a ha
        rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        exacts [mem_Sh.2 (f1 u hu), mem_Sh.2 (f1 w hw)])
    rw [Finset.sum_pair hne] at h3
    have := S.sent_sum
    have := S.arrows_le
    omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.1 (by omega : 0 < ((wingRays x).filter fun u => 3 ≤ mm 𝔾 u).card)
  have := Finset.card_le_card_of_injOn (s := (wingRays x).filter fun u => 3 ≤ mm 𝔾 u) (t := basesAt (bases 𝔾) (f u₀)) F
    (fun u hu => mem_basesAt.2 ⟨f2 u hu, one u hu u₀ hu₀ ▸ f4 u hu⟩) (fun u hu w hw h => by
      by_contra hne
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (by rw [S.card_loose]; norm_num : 0 < (loose x).card)
      obtain ⟨c, c1, c2⟩ := meets S.sq (f2 u hu) (f3 u hu) (by rw [h]; exact f3 w hw) hne ((hb u hu).2.1 t ht)
        ((hb w hw).2.1 t ht)
      have t1 := Finset.mem_filter.1 ht
      have := S.same_base (t1.2 c c2) (f2 u hu) t1.1 c1 c2
      exact t1.2 _ (this ▸ f4 u hu) (f1 u hu))
  have h3 : (basesAt (bases 𝔾) (f u₀)).card = 3 := S.shared_iff.1 (f1 u₀ hu₀)
  omega

/-- `∑_W m ≤ 36 + 3 - A`. -/
theorem wing_sum : ∑ v ∈ wingRays x, mm 𝔾 v + (arrows x).card ≤ 39 := by
  have h1 : ∀ v ∈ wingRays x, mm 𝔾 v + (if v ∈ arrows x then 1 else 0) ≤ 2 + if 3 ≤ mm 𝔾 v then 1 else 0 := by
    intro v hv
    obtain ⟨-, v1, v2⟩ := Finset.mem_filter.1 hv
    by_cases ha : v ∈ arrows x
    · rw [if_pos ha, (S.arrow_mem ha).2.1]; split_ifs <;> omega
    · rw [if_neg ha]
      split_ifs with h
      · obtain ⟨y, y1, y2⟩ := zz_pos_iff.1 v2
        have := (S.big v1 y2 (com_of_mate y1) h).1; omega
      · omega
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter, Finset.sum_const,
    S.card_wingRays] at h2
  have h3 : (wingRays x).filter (fun v => v ∈ arrows x) = arrows x := by
    ext v
    simp only [Finset.mem_filter, wingRays, arrows, Finset.mem_univ, true_and]; tauto
  rw [h3] at h2
  have := S.big_le
  simp only [smul_eq_mul] at h2
  omega

theorem split_private (f : V → ℕ) : ∑ v with ¬IsShared 𝔾 v, f v = ∑ v ∈ wingRays x, f v + ∑ v ∈ looseRays x, f v := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun v => 0 < zz 𝔾 v), Finset.filter_filter, Finset.filter_filter]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v; simp [looseRays]

theorem split_all (f : V → ℕ) : ∑ v, f v = ∑ v ∈ Sh 𝔾, f v + ∑ v with ¬IsShared 𝔾 v, f v :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- The centres among the extra neighbours of the private rays: `∑ q = M`. -/
theorem private_qq : ∑ v with ¬IsShared 𝔾 v, qq 𝔾 v = ∑ c ∈ Sh 𝔾, mm 𝔾 c := by
  have h := qq_sum (x := x)
  rw [S.split_all, Finset.sum_eq_zero fun v hv => S.qq_centre (mem_Sh.1 hv), zero_add] at h
  exact h

/-- **(2)**: `2 E ≤ 72 - M + A`. -/
theorem ineq_two : 2 * numExtra 𝔾 + ∑ c ∈ Sh 𝔾, mm 𝔾 c ≤ 72 + (arrows x).card := by
  have h1 := sum_mm (G := 𝔾)
  rw [S.split_all, S.split_private] at h1
  have h2 := S.private_qq
  rw [S.split_private] at h2
  have h3 : ∑ v ∈ wingRays x, qq 𝔾 v = (arrows x).card := by
    rw [Finset.card_eq_sum_ones]
    have : arrows x ⊆ wingRays x := fun v hv => by
      obtain ⟨-, a, b, c⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, b⟩
    rw [← Finset.sum_subset this]
    · exact Finset.sum_congr rfl fun v hv => (S.arrow_mem hv).2.2.1
    · intro v hv hn
      obtain ⟨-, a, b⟩ := Finset.mem_filter.1 hv
      by_contra h
      exact hn (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, b, Nat.pos_of_ne_zero h⟩)
  have h4 := S.loose_sum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  have h5 := S.wing_sum
  omega

/-! ### The ranges needed for (4) -/

/-- **The range of `m`, `q` at a private ray**: `m + q ≤ 4`, or `m = 5`, `q = 0`.  In the first case `(m, q)` is not `(3, 2)`, and
`q = 2` only with `m = 2`. -/
theorem range {v : V} (hv : ¬IsShared 𝔾 v) :
    (mm 𝔾 v + qq 𝔾 v ≤ 4 ∧ (qq 𝔾 v = 2 → mm 𝔾 v = 2)) ∨ (mm 𝔾 v = 5 ∧ qq 𝔾 v = 0 ∧ zz 𝔾 v = 0 ∧
      3 ≤ ((partners 𝔾 v).filter fun u => ¬IsShared 𝔾 u ∧ mm 𝔾 u = 1 ∧ qq 𝔾 u = 0).card ∧
      ((partners 𝔾 v).filter fun u => 3 ≤ mm 𝔾 u + qq 𝔾 u).card ≤ 2) := by
  have k := S.load_private hv
  have hq := qq_le (G := 𝔾) v
  by_cases h : mm 𝔾 v + qq 𝔾 v ≤ 4 ∧ (qq 𝔾 v = 2 → mm 𝔾 v = 2)
  · exact Or.inl h
  refine Or.inr ?_
  have z0 : zz 𝔾 v = 0 := by omega
  obtain ⟨B, hB, vB⟩ := S.covered v
  have hl := S.loose_base (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, z0⟩) hB vB
  -- two other loose bases
  have h2 : ((partners 𝔾 v).filter fun a => a ∈ looseRays x).card ≤ 2 := by
    refine (S.loose_nbrs v).trans ?_
    have : (loose x).filter (fun t => t ∈ touched 𝔾 v ∧ v ∉ t) ⊆ (loose x).erase B := fun t ht => by
      obtain ⟨t1, -, t3⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_erase.2 ⟨by rintro rfl; exact t3 vB, t1⟩
    have := Finset.card_le_card this
    rwa [Finset.card_erase_of_mem hl, S.card_loose] at this
  -- a private extra neighbour outside the loose bases has `k ≥ 3`
  have out : ∀ u, Partner 𝔾 v u → ¬IsShared 𝔾 u → u ∉ looseRays x →
      mm 𝔾 v + 2 * qq 𝔾 v ≤ 5 ∧ (mm 𝔾 v + 2 * qq 𝔾 v = 5 → mm 𝔾 u = 1 ∧ qq 𝔾 u = 0) := by
    intro u hu pu hn
    have : zz 𝔾 u ≠ 0 := fun h => hn (Finset.mem_filter.2 ⟨Finset.mem_univ _, pu, h⟩)
    have := S.pair hu
    have := S.mm_ge pu
    refine ⟨by omega, fun _ => ⟨by omega, by omega⟩⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := partners 𝔾 v) (fun a => a ∈ looseRays x)
  have hc : (partners 𝔾 v).card = mm 𝔾 v := rfl
  rw [hc] at hsplit
  have hq' : ((partners 𝔾 v).filter fun a => a ∉ looseRays x).card ≤
      ((partners 𝔾 v).filter fun a => ¬IsShared 𝔾 a ∧ a ∉ looseRays x).card + qq 𝔾 v := by
    unfold qq
    refine le_trans (Finset.card_le_card fun a ha => ?_) (Finset.card_union_le _ _)
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
    by_cases h : IsShared 𝔾 a
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨a1, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨a1, h, a2⟩)
  obtain ⟨u, hu⟩ : ((partners 𝔾 v).filter fun a => ¬IsShared 𝔾 a ∧ a ∉ looseRays x).Nonempty :=
    Finset.card_pos.1 (by omega)
  obtain ⟨u1, u2, u3⟩ := Finset.mem_filter.1 hu
  have k5 := (out u (mem_par.1 u1) u2 u3).1
  have q0 : qq 𝔾 v = 0 := by omega
  have m5 : mm 𝔾 v = 5 := by omega
  refine ⟨m5, q0, z0, ?_, ?_⟩
  · have : (partners 𝔾 v).filter (fun a => ¬IsShared 𝔾 a ∧ a ∉ looseRays x) ⊆
        (partners 𝔾 v).filter fun u => ¬IsShared 𝔾 u ∧ mm 𝔾 u = 1 ∧ qq 𝔾 u = 0 := fun a ha => by
      obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 ⟨a1, a2, (out a (mem_par.1 a1) a2 a3).2 (by omega)⟩
    have := Finset.card_le_card this
    omega
  · refine le_trans (Finset.card_le_card fun a ha => ?_) h2
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
    refine Finset.mem_filter.2 ⟨a1, ?_⟩
    by_contra hn
    have pa : ¬IsShared 𝔾 a := fun h => by
      have := qq_pos_iff.2 ⟨a, mem_par.1 a1, h⟩; omega
    have := (out a (mem_par.1 a1) pa hn).2 (by omega)
    omega

/-- **`d ≥ A + 3 · (number of rays with m = 5)`**: the private rays with one extra neighbour that are no arrows. -/
theorem ones_ge : (arrows x).card + 3 * (Finset.univ.filter fun v => ¬IsShared 𝔾 v ∧ mm 𝔾 v = 5).card ≤
    (Finset.univ.filter fun v => ¬IsShared 𝔾 v ∧ mm 𝔾 v = 1).card := by
  set P := Finset.univ.filter fun v => ¬IsShared 𝔾 v ∧ mm 𝔾 v = 5
  let f := fun v => (partners 𝔾 v).filter fun u => ¬IsShared 𝔾 u ∧ mm 𝔾 u = 1 ∧ qq 𝔾 u = 0
  have h3 : 3 * P.card ≤ (P.biUnion f).card := by
    rw [Finset.card_biUnion]
    · have := Finset.card_nsmul_le_sum P (fun v => (f v).card) 3 fun v hv => by
        obtain ⟨-, v1, v2⟩ := Finset.mem_filter.1 hv
        rcases S.range v1 with h | h
        · omega
        · exact h.2.2.2.1
      rw [smul_eq_mul] at this; omega
    · intro v hv w hw hvw
      rw [Function.onFun, Finset.disjoint_left]
      intro u h1 h2
      obtain ⟨a1, a2, a3, a4⟩ := Finset.mem_filter.1 h1
      obtain ⟨b1, -⟩ := Finset.mem_filter.1 h2
      exact hvw (Finset.card_le_one.1 a3.le v (mem_par.2 (partner_symm (mem_par.1 a1))) w
        (mem_par.2 (partner_symm (mem_par.1 b1))))
  have hd : Disjoint (arrows x) (P.biUnion f) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨v, -, h2⟩ := Finset.mem_biUnion.1 h2
    have := (Finset.mem_filter.1 h2).2.2.2
    have := (S.arrow_mem h1).2.2.1
    omega
  refine le_trans (Nat.add_le_add_left h3 _) ?_
  rw [← Finset.card_union_of_disjoint hd]
  refine Finset.card_le_card (Finset.union_subset (fun u hu => ?_) fun u hu => ?_)
  · have := S.arrow_mem hu
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this.1, this.2.1⟩
  · obtain ⟨v, -, h2⟩ := Finset.mem_biUnion.1 hu
    have := (Finset.mem_filter.1 h2).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this.1, this.2.1⟩

end Stars
end ThreeStars
