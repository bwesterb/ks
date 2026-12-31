import OrdinaryStars.Basic

/-!
# Sections 1 (last part) and 2 of 056s: arrows, `k ≤ 3` at a high centre, at most one mixed basis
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

/-- The endpoints of the *arrows*: private mates of a high centre with another high centre as extra neighbour. -/
noncomputable def arrows (x : V → E) : Finset V := {u | numBases (orthGraph x) u = 1 ∧ 0 < zc x u ∧ 0 < pp x u}

namespace Stars
variable (S : Stars x h)
include S

/-- **`b ≥ 1` if `s ≤ 1`**: the ordinary centre has an extra neighbour unless both its bases are mixed. -/
theorem mm_h_pos (hs : zc x h ≤ 1) : 1 ≤ mm 𝔾 h := by
  by_contra hb
  have hm : partners 𝔾 h = ∅ := Finset.card_eq_zero.1 (by unfold mm at hb; omega)
  have nb : ∀ u, (𝔾).Adj h u → Com 𝔾 h u := fun u hu => (adj_split hu).resolve_left fun p => by
    have := mem_par.2 p; rw [hm] at this; simp at this
  obtain ⟨A, B, hAB, hE⟩ := Finset.card_eq_two.1 S.two
  have mem2 : ∀ t, t ∈ bases 𝔾 → h ∈ t → t = A ∨ t = B := fun t h1 h2 => by
    have : t ∈ basesAt (bases 𝔾) h := mem_basesAt.2 ⟨h1, h2⟩
    rw [hE] at this; simpa using this
  obtain ⟨hA, hA'⟩ := mem_basesAt.1 (show A ∈ basesAt (bases 𝔾) h by rw [hE]; simp)
  obtain ⟨hB, hB'⟩ := mem_basesAt.1 (show B ∈ basesAt (bases 𝔾) h by rw [hE]; simp)
  -- if all high mates are in `P`, the other base `Q` is private
  have key : ∀ P Q : Finset V, P ∈ bases 𝔾 → Q ∈ bases 𝔾 → h ∈ P → h ∈ Q → (∀ t, t ∈ bases 𝔾 → h ∈ t → t = P ∨ t = Q) →
      (∀ u ∈ Q, u ≠ h → numBases 𝔾 u = 1) → False := by
    intro P Q hP hQ hhP hhQ mem2 pQ
    -- a private ray of `P`
    obtain ⟨r, rP, rh, r1⟩ : ∃ r ∈ P, r ≠ h ∧ numBases 𝔾 r = 1 := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := tri_mem (mem_bases.1 hP) hhP
      rcases S.rest a with e | e | e
      · exact absurd e.symm ha.ne
      · exact ⟨a, by simp, ha.ne.symm, e⟩
      rcases S.rest b with e' | e' | e'
      · exact absurd e'.symm hb.ne
      · exact ⟨b, by simp, hb.ne.symm, e'⟩
      · exact absurd hab (S.hi_apart e e')
    obtain ⟨c, c1, c2, c3⟩ := S.twelve.critical r
    have c3 : ∀ t ∈ bases 𝔾, r ∉ t → ∃ v ∈ t, v ∈ c := c3
    have only : ∀ t ∈ bases 𝔾, r ∈ t → t = P := fun t h1 h2 => base_private r1 h1 hP h2 rP
    -- `P` is missed
    have miss : ∀ v ∈ P, v ∉ c := by
      obtain ⟨t, ht, hm⟩ := S.ks.uncol c c2
      by_cases e : r ∈ t
      · obtain rfl := only t ht e; exact hm
      · obtain ⟨v, v1, v2⟩ := c3 t ht e; exact absurd v2 (hm v v1)
    -- switch `h` on
    obtain ⟨t, ht, hm⟩ := S.ks.uncol {v | v ∈ c ∧ v ∉ Q ∨ v = h} (by
      have hc : ∀ v, v ∈ c → v ∉ Q → ¬(𝔾).Adj h v := fun v h1 h2 h3 => by
        obtain ⟨t, t1, t2, t3⟩ := nb v h3
        rcases mem2 t t1 t2 with rfl | rfl
        exacts [miss v t3 h1, h2 t3]
      rintro u (⟨h1, h2⟩ | rfl) w (⟨h3, h4⟩ | rfl)
      · exact c2 u h1 w h3
      · exact fun o => hc u h1 h2 o.symm
      · exact hc w h3 h4
      · exact (𝔾).loopless.irrefl _)
    have ht' : h ∉ t := fun k => hm h k (Or.inr rfl)
    have rt : r ∉ t := fun k => ht' (only t ht k ▸ hhP)
    obtain ⟨v, v1, v2⟩ := c3 t ht rt
    refine hm v v1 (Or.inl ⟨v2, fun v3 => ?_⟩)
    have hvh : v ≠ h := by rintro rfl; exact ht' v1
    exact ht' (base_private (pQ v v3 hvh) hQ ht v3 v1 ▸ hhQ)
  by_cases hq : ∀ u ∈ B, u ≠ h → numBases 𝔾 u = 1
  · exact key A B hA hB hA' hB' mem2 hq
  · push Not at hq
    obtain ⟨w, w1, w2, w3⟩ := hq
    have w4 : numBases 𝔾 w = 3 := by rcases S.rest w with e | e | e; exacts [absurd e w2, absurd e w3, e]
    refine key B A hB hA hB' hA' (fun t a b => (mem2 t a b).symm) fun u u1 u2 => ?_
    by_contra u3
    have u4 : numBases 𝔾 u = 3 := by rcases S.rest u with e | e | e; exacts [absurd e u2, absurd e u3, e]
    have hm : ∀ a t, t ∈ bases 𝔾 → h ∈ t → a ∈ t → a ≠ h → numBases 𝔾 a = 3 → a ∈ {u ∈ mates 𝔾 h | numBases 𝔾 u = 3} :=
      fun a t t1 t2 t3 t4 t5 => Finset.mem_filter.2 ⟨mem_mates_of t1 t2 t3 t4, t5⟩
    have : u = w := Finset.card_le_one.1 hs u (hm u A hA hA' u1 u2 u4) w (hm w B hB hB' w1 w2 w4)
    subst this
    exact hAB (base_unique S.sq hA hB u2 u1 hA' w1 hB')

theorem load_h_ge : 2 ≤ load 𝔾 h ∨ zc x h = 0 := by
  rw [S.load_h]; omega

/-- With a mixed basis `k(h) ≥ 3`. -/
theorem load_h_ge3 (hs : 1 ≤ zc x h) : 3 ≤ load 𝔾 h := by
  rw [S.load_h]
  by_cases h2 : zc x h ≤ 1
  · have := S.mm_h_pos h2; omega
  · omega

/-- The base of a private mate `u` of a high centre `y`, with the third ray `v`: private or `h`. -/
theorem wing {u y : V} (hu : numBases 𝔾 u = 1) (hy : numBases 𝔾 y = 3) (hc : Com 𝔾 u y) : ∃ v, (𝔾).Adj y u ∧ (𝔾).Adj y v ∧
    (𝔾).Adj u v ∧ ({y, u, v} : Finset V) ∈ bases 𝔾 ∧ (v = h ∨ numBases 𝔾 v = 1) := by
  obtain ⟨t, ht, ut, yt⟩ := hc
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := tri_mem (mem_bases.1 ht) yt
  have key : ∀ a, (𝔾).Adj y a → a = h ∨ numBases 𝔾 a = 1 := fun a ha => by
    rcases S.rest a with e | e | e
    exacts [Or.inl e, Or.inr e, absurd ha (S.hi_apart hy e)]
  simp only [Finset.mem_insert, Finset.mem_singleton] at ut
  rcases ut with rfl | rfl | rfl
  · omega
  · exact ⟨q, hp, hq, hpq, ht, key q hq⟩
  · exact ⟨p, hq, hp, hpq.symm, by rwa [Finset.pair_comm u p], key p hp⟩

theorem private_side {p q r : V} (hp : numBases 𝔾 p = 1) (pq : (𝔾).Adj p q) (pr : (𝔾).Adj p r) (qr : (𝔾).Adj q r)
    (hm : mm 𝔾 p ≤ 1) : (side 𝔾 p q r).Subsingleton :=
  S.side_sub pq pr hm fun u ⟨s, s1, s2, s3⟩ _ => by
    have := base_private hp s1 (base_of pq pr qr) s2 (by simp)
    rw [this] at s3; simpa using s3

/-- **The count at a wing** `(y, u, v)`, `u` and `v` private: `9 - k(y) - t(u) - t(v)` untouched bases. -/
theorem wing_count {y u v : V} (hy : numBases 𝔾 y = 3) (hu : numBases 𝔾 u = 1) (hv : numBases 𝔾 v = 1) (yu : (𝔾).Adj y u)
    (yv : (𝔾).Adj y v) (uv : (𝔾).Adj u v) :
    zc x u = 1 ∧ zc x v = 1 ∧ zh x h u = 0 ∧ zh x h v = 0 ∧
    load 𝔾 y + (mm 𝔾 u + 2 * pp x u + oo x h u) + (mm 𝔾 v + 2 * pp x v + oo x h v) ≤ 9 ∧
    (mm 𝔾 u ≤ 1 → load 𝔾 y + (mm 𝔾 u + 2 * pp x u + oo x h u) + (mm 𝔾 v + 2 * pp x v + oo x h v) ≤ 7) ∧
    (mm 𝔾 u ≤ 1 → mm 𝔾 v ≤ 1 → load 𝔾 y + (mm 𝔾 u + 2 * pp x u + oo x h u) + (mm 𝔾 v + 2 * pp x v + oo x h v) ≤ 6) := by
  have hF : ({y, u, v} : Finset V) ∈ bases 𝔾 := base_of yu yv uv
  have z1 : zc x u = 1 := le_antisymm (S.zc_le hu) (zc_pos.2 ⟨y, yu.ne, ⟨_, hF, by simp, by simp⟩, hy⟩)
  have z2 : zc x v = 1 := le_antisymm (S.zc_le hv) (zc_pos.2 ⟨y, yv.ne, ⟨_, hF, by simp, by simp⟩, hy⟩)
  have nh : ∀ a, numBases 𝔾 a = 1 → a ∈ ({y, u, v} : Finset V) → zh x h a = 0 := fun a ha haF => by
    by_contra hn
    have h1 : zh x h a = 1 := by have := zh_le (x := x) (h := h) a; omega
    obtain ⟨h2, t, t1, t2, t3⟩ := zh_one.1 h1
    rw [base_private ha t1 hF t2 haF] at t3
    simp only [Finset.mem_insert, Finset.mem_singleton] at t3
    have := S.two
    rcases t3 with rfl | rfl | rfl <;> omega
  have n1 := nh u hu (by simp)
  have n2 := nh v hv (by simp)
  obtain ⟨g0, g1, g2⟩ := S.rule_B' yu.symm uv yv
  have e1 := S.load_eq u
  have e2 := S.load_eq v
  rw [z1, n1] at e1
  rw [z2, n2] at e2
  rw [hy, hu, hv] at g0 g1 g2
  refine ⟨z1, z2, n1, n2, by omega, fun m1 => ?_, fun m1 m2 => ?_⟩
  · have := g1 (S.private_side hu yu.symm uv yv m1); omega
  · obtain ⟨-, -, g2⟩ := S.rule_B' uv yu.symm yv.symm
    rw [hy, hu, hv] at g2
    have := g2 (S.private_side hu uv yu.symm yv.symm m1) (S.private_side hv uv.symm yv.symm yu.symm m2); omega

/-- In a mixed base the high centre has only its extra neighbours as side rays. -/
theorem mixed_side {y B : V} (hy : numBases 𝔾 y = 3) (yh : (𝔾).Adj y h) (yB : (𝔾).Adj y B) (hm : mm 𝔾 y ≤ 1) :
    (side 𝔾 y h B).Subsingleton ∧ (side 𝔾 y B h).Subsingleton := by
  have key : ∀ u, Com 𝔾 y u → numBases 𝔾 u ≠ 1 → u = y ∨ u = h := fun u h1 h2 => by
    rcases S.rest u with e | e | e
    exacts [Or.inr e, absurd e h2, Or.inl (S.hi_com hy e h1).symm]
  exact ⟨S.side_sub yh yB hm fun u a b => (key u a b).imp id Or.inl, S.side_sub yB yh hm fun u a b => (key u a b).imp id Or.inr⟩

/-- **The count at a mixed base** `(y, h, B)`: `11 - k(y) - k(h) - t(B)` untouched bases; the ordinary centre has `b + s - 1` side
rays. -/
theorem mixed_count {y B : V} (hy : numBases 𝔾 y = 3) (hB : numBases 𝔾 B = 1) (yh : (𝔾).Adj y h) (yB : (𝔾).Adj y B)
    (hhB : (𝔾).Adj h B) :
    zc x B = 1 ∧ zh x h B = 1 ∧ oo x h B = 0 ∧ zh x h y = 1 ∧ 1 ≤ zc x h ∧
    (mm 𝔾 B ≤ 1 → load 𝔾 y + load 𝔾 h + (mm 𝔾 B + 2 * pp x B) ≤ 9) ∧
    (mm 𝔾 h ≤ 1 → zc x h = 1 → load 𝔾 y + load 𝔾 h + (mm 𝔾 B + 2 * pp x B) ≤ 9) ∧
    (mm 𝔾 B ≤ 1 → mm 𝔾 h ≤ 1 → zc x h = 1 → load 𝔾 y + load 𝔾 h + (mm 𝔾 B + 2 * pp x B) ≤ 8) ∧
    (mm 𝔾 B ≤ 1 → mm 𝔾 y ≤ 1 → load 𝔾 y + load 𝔾 h + (mm 𝔾 B + 2 * pp x B) ≤ 8) ∧
    (mm 𝔾 y ≤ 1 → mm 𝔾 h ≤ 1 → zc x h = 1 → load 𝔾 y + load 𝔾 h + (mm 𝔾 B + 2 * pp x B) ≤ 8) := by
  have hF : ({y, h, B} : Finset V) ∈ bases 𝔾 := base_of yh yB hhB
  have z1 : zc x B = 1 := le_antisymm (S.zc_le hB) (zc_pos.2 ⟨y, yB.ne, ⟨_, hF, by simp, by simp⟩, hy⟩)
  have z2 : zh x h B = 1 := zh_one.2 ⟨hhB.ne, _, hF, by simp, by simp⟩
  have z3 : oo x h B = 0 := by have := S.oo_zh B; omega
  have z4 : zh x h y = 1 := zh_one.2 ⟨yh.ne.symm, _, hF, by simp, by simp⟩
  have z5 : 1 ≤ zc x h := zc_pos.2 ⟨y, yh.ne, ⟨_, hF, by simp, by simp⟩, hy⟩
  have e := S.load_eq B
  rw [z1, z2, z3] at e
  have hsB := S.private_side hB hhB.symm yB.symm yh.symm
  have hsB' := S.private_side hB yB.symm hhB.symm yh
  have hsh : mm 𝔾 h ≤ 1 → zc x h = 1 → (side 𝔾 h B y).Subsingleton ∧ (side 𝔾 h y B).Subsingleton := fun m1 s1 => by
    have key : ∀ u, Com 𝔾 h u → numBases 𝔾 u ≠ 1 → u = h ∨ u = y := fun u h1 h2 => by
      rcases S.rest u with e | e | e
      · exact Or.inl e
      · exact absurd e h2
      · refine Or.inr (Finset.card_le_one.1 s1.le u ?_ y ?_)
        · exact Finset.mem_filter.2 ⟨mem_mates.2 ⟨S.h_ne e, h1⟩, e⟩
        · exact Finset.mem_filter.2 ⟨mem_mates.2 ⟨yh.ne, _, hF, by simp, by simp⟩, hy⟩
    exact ⟨S.side_sub hhB yh.symm m1 fun u a b => (key u a b).imp id Or.inr,
      S.side_sub yh.symm hhB m1 fun u a b => (key u a b).imp id Or.inl⟩
  have r2 := S.two
  refine ⟨z1, z2, z3, z4, z5, fun m1 => ?_, fun m1 s1 => ?_, fun m1 m2 s1 => ?_, fun m1 m2 => ?_, fun m1 m2 s1 => ?_⟩
  · have := (S.rule_B' hhB.symm yB.symm yh.symm).2.1 (hsB m1); omega
  · have := (S.rule_B' hhB yh.symm yB.symm).2.1 (hsh m1 s1).1; omega
  · have := (S.rule_B' hhB.symm yB.symm yh.symm).2.2 (hsB m1) (hsh m2 s1).1; omega
  · have := (S.rule_B' yB.symm hhB.symm yh).2.2 (hsB' m1) (S.mixed_side hy yh yB m2).2; omega
  · have := (S.rule_B' yh yB hhB).2.2 (S.mixed_side hy yh yB m1).1 (hsh m2 s1).2; omega

/-! ### Section 2: arrows -/

theorem third_centre (a b : V) : ∃ z, numBases 𝔾 z = 3 ∧ z ≠ a ∧ z ≠ b := by
  obtain ⟨z, hz, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := hi x)
    (by rw [S.three]; exact lt_of_le_of_lt Finset.card_le_two (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
  exact ⟨z, mem_hi.1 hz, hh⟩

/-- **Every arrow has a private endpoint `u` with `m(u) = 1` and a receiving centre `y` with `k(y) = 2`**; if `u` is in a mixed
base, then `k(h) ≤ 3`. -/
theorem arrow {u y : V} (hu : numBases 𝔾 u = 1) (hq : 0 < pp x u) (hy : numBases 𝔾 y = 3) (hc : Com 𝔾 u y) :
    mm 𝔾 u = 1 ∧ pp x u = 1 ∧ zc x u = 1 ∧ oo x h u = 0 ∧ load 𝔾 y = 2 ∧ (zh x h u = 1 → load 𝔾 h ≤ 3) := by
  obtain ⟨v, yu, yv, uv, hF, hv⟩ := S.wing hu hy hc
  obtain ⟨c, hc1, hc2⟩ := pp_pos.1 hq
  have k1 := S.load_private hu
  have k2 := S.load2 (partner_symm hc1)
  rw [S.load_eq u] at k2
  have c2 := S.hi_load_ge hc2
  have y2 := S.hi_load_ge hy
  have mq := pp_oo_le S.two (x := x) u
  rcases hv with rfl | hv
  · -- the endpoint in a mixed base
    obtain ⟨z1, z2, z3, z4, z5, g1, g2, g3, g4, -⟩ := S.mixed_count hy hu yv yu uv.symm
    have h3 := S.load_h_ge3 z5
    have hl := S.load_h
    have p1 : pp x u = 1 := by omega
    have m1 : mm 𝔾 u = 1 := by omega
    have a1 := g1 m1.le
    have a3 := g3 m1.le
    have ly : load 𝔾 y = 2 := by
      by_contra hne
      have := a3 (by omega) (by omega)
      omega
    have := S.load_hi hy
    exact ⟨m1, p1, z1, z3, ly, fun _ => by have := g4 m1.le (by omega); omega⟩
  obtain ⟨z1, z2, n1, n2, g0, g1, g2⟩ := S.wing_count hy hu hv yu yv uv
  have mv := S.mm_ge hv
  have q1 : pp x u = 1 := by omega
  have onF : ∀ a, Com 𝔾 u a → a = y ∨ a = u ∨ a = v := by
    rintro a ⟨t, h1, h2, h3⟩
    obtain rfl := base_private hu h1 hF h2 (by simp)
    simpa using h3
  have qv : ∀ z, numBases 𝔾 z = 3 → z ≠ y → (𝔾).Adj z v → 0 < pp x v := by
    intro z hz hzy o
    refine pp_pos.2 ⟨z, partner_iff.2 ⟨o.symm, ?_⟩, hz⟩
    intro hh
    exact hzy (S.hi_unique hv hz hy hh ⟨_, hF, by simp, by simp⟩)
  have m1 : mm 𝔾 u = 1 := by
    by_contra hm
    have m2 : mm 𝔾 u = 2 := by have := S.mm_ge hu; omega
    have o0 : oo x h u = 0 := by omega
    -- the other extra neighbour
    obtain ⟨w, hw, hwc⟩ := Finset.exists_mem_ne (s := partners 𝔾 u) (by unfold mm at m2; omega) c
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
      rw [Finset.card_eq_three.2 ⟨a, c, w, hn.1, hn.2, hwc.symm, rfl⟩] at this
      unfold mm at m2; omega
    have wh : w ≠ h := by rintro rfl; have := oo_one.2 hw; omega
    have w3 : numBases 𝔾 w ≠ 3 := by
      intro hs
      have : ({c, w} : Finset V) ⊆ {a ∈ partners 𝔾 u | numBases 𝔾 a = 3} := by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        exacts [Finset.mem_filter.2 ⟨mem_par.2 hc1, hc2⟩, Finset.mem_filter.2 ⟨mem_par.2 hw, hs⟩]
      have := Finset.card_le_card this
      rw [Finset.card_pair hwc.symm] at this
      have : 2 ≤ pp x u := this
      omega
    have w1 : numBases 𝔾 w = 1 := by rcases S.rest w with e | e | e; exacts [absurd e wh, e, absurd e w3]
    have zw : zc x w = 0 := by
      have := S.load2 hw; rw [S.load_eq, S.load_eq] at this
      have := S.mm_ge w1; omega
    obtain ⟨z, hz, zy, zc'⟩ := S.third_centre y c
    have zu : u ≠ z := by rintro rfl; omega
    rcases S.rule_V (v := u) (z := z) (by rw [S.load_eq, hu]; omega) hz zu with hh | ⟨a, h1, h2, h3⟩ | ⟨a, h1, h2, h3⟩
    · rcases adj_split hh with hh | hh
      · rcases two z hh with rfl | rfl
        exacts [zc' rfl, w3 hz]
      · exact zy (S.hi_unique hu hz hy hh hc)
    · rcases adj_split h1 with hh | hh
      · rcases two a hh with rfl | rfl
        · exact h3 (S.hi_com hz hc2 h2).symm
        · have : 0 < zc x a := zc_pos.2 ⟨z, h3.symm, com_symm h2, hz⟩
          omega
      · rcases onF a hh with rfl | rfl | rfl
        · exact h3 (S.hi_com hz hy h2).symm
        · exact h1.ne rfl
        · exact zy (S.hi_unique hv hz hy (com_symm h2) ⟨_, hF, by simp, by simp⟩)
    · rcases onF a h2 with rfl | rfl | rfl
      · exact S.hi_apart hz hy h1
      · exact h3 rfl
      · have := qv z hz zy h1
        obtain ⟨-, -, -, -, -, g3, -⟩ := S.wing_count hy hv hu yv yu uv.symm
        have := g3 (by omega)
        omega
  refine ⟨m1, q1, z1, by omega, ?_, fun k => by omega⟩
  by_contra hne
  have := g1 m1.le
  have := g2 m1.le (by omega)
  omega

/-- An extra neighbour of a high centre in a base with another one is an arrow, or it is `h`. -/
theorem arrow_of {c a z : V} (hc : numBases 𝔾 c = 3) (hz : numBases 𝔾 z = 3) (hcz : c ≠ z) (h1 : (𝔾).Adj c a) (h2 : Com 𝔾 z a)
    (h3 : a ≠ z) : a = h ∨ numBases 𝔾 a = 1 ∧ Partner 𝔾 c a ∧ 0 < pp x a ∧ 0 < zc x a := by
  rcases S.rest a with e | e | e
  · exact Or.inl e
  · have hp : Partner 𝔾 c a :=
      partner_iff.2 ⟨h1, fun hh => hcz (S.hi_unique e hc hz (com_symm hh) (com_symm h2))⟩
    exact Or.inr ⟨e, hp, pp_pos.2 ⟨c, partner_symm hp, hc⟩, zc_pos.2 ⟨z, h3.symm, com_symm h2, hz⟩⟩
  · exact absurd (S.hi_com hz e h2).symm h3

/-- **Interactions** of a high centre `c` with `k(c) ≥ 3` and another one `z`: an arrow from `c` to `z`, or `h` is orthogonal to
both and a mate of one of them. -/
theorem interact {c z : V} (hc : numBases 𝔾 c = 3) (h3 : 3 ≤ load 𝔾 c) (hz : numBases 𝔾 z = 3) (hcz : c ≠ z) :
    (∃ a, a ∈ arrows x ∧ Partner 𝔾 c a ∧ Com 𝔾 z a) ∨ ((𝔾).Adj c h ∧ (𝔾).Adj z h ∧ 1 ≤ zc x h) := by
  have hm : ∀ d, numBases 𝔾 d = 3 → Com 𝔾 d h → (𝔾).Adj d h ∧ 1 ≤ zc x h := fun d hd hcom =>
    ⟨com_adj hcom (S.h_ne hd), zc_pos.2 ⟨d, S.h_ne hd, com_symm hcom, hd⟩⟩
  rcases S.rule_V (v := c) (z := z) (by omega) hz hcz with hh | ⟨a, h1, h2, h3'⟩ | ⟨a, h1, h2, h3'⟩
  · exact absurd hh (S.hi_apart hc hz)
  · rcases S.arrow_of hc hz hcz h1 h2 h3' with rfl | ⟨a1, a2, a3, a4⟩
    · obtain ⟨b1, b2⟩ := hm z hz h2; exact Or.inr ⟨h1, b1, b2⟩
    · exact Or.inl ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, a1, a4, a3⟩, a2, h2⟩
  · rcases S.arrow_of hz hc hcz.symm h1 h2 h3' with rfl | ⟨a1, a2, a3, a4⟩
    · obtain ⟨b1, b2⟩ := hm c hc h2; exact Or.inr ⟨b1, h1, b2⟩
    · have := (S.arrow a1 a3 hc (com_symm h2)).2.2.2.2.1; omega

theorem arrow_mem {u : V} (hu : u ∈ arrows x) : numBases 𝔾 u = 1 ∧ mm 𝔾 u = 1 ∧ pp x u = 1 ∧ zc x u = 1 ∧ oo x h u = 0 ∧
    (zh x h u = 1 → load 𝔾 h ≤ 3) := by
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hu
  obtain ⟨y, y0, y1, y2⟩ := zc_pos.1 h2
  obtain ⟨a, b, c, d, -, e⟩ := S.arrow h1 h3 y2 y1
  exact ⟨h1, a, b, c, d, e⟩

/-- **`k ≤ 3` at every high centre.** -/
theorem hi_le {c : V} (hc : numBases 𝔾 c = 3) : load 𝔾 c ≤ 3 := by
  by_contra h4
  have key : ∀ z, numBases 𝔾 z = 3 → z ≠ c → (𝔾).Adj c h ∧ (𝔾).Adj z h := fun z hz hzc => by
    rcases S.interact hc (by omega) hz hzc.symm with ⟨a, a1, a2, a3⟩ | ⟨a1, a2, -⟩
    · obtain ⟨b1, b2, b3, b4, -, -⟩ := S.arrow_mem a1
      have := S.load2 a2
      rw [S.load_eq a] at this; omega
    · exact ⟨a1, a2⟩
  obtain ⟨z, hz, zc', -⟩ := S.third_centre c c
  obtain ⟨w, hw, wc, wz⟩ := S.third_centre c z
  exact S.not_three hc hz hw zc'.symm wc.symm wz.symm (key z hz zc').1 (key z hz zc').2 (key w hw wc).2

/-- **At most one mixed basis.** -/
theorem s_le : zc x h ≤ 1 := by
  by_contra hs
  have hl := S.load_h_le
  have b1 := pp_le (x := x) h
  have hr := S.load_h
  -- a high centre not orthogonal to `h`
  obtain ⟨z, hz, hzn⟩ : ∃ z, numBases 𝔾 z = 3 ∧ ¬(𝔾).Adj z h := by
    by_contra hn
    push Not at hn
    obtain ⟨a, ha, -⟩ := S.third_centre h h
    obtain ⟨b, hb, hba, -⟩ := S.third_centre a a
    obtain ⟨c, hc, hca, hcb⟩ := S.third_centre a b
    exact S.not_three ha hb hc hba.symm hca.symm hcb.symm (hn a ha) (hn b hb) (hn c hc)
  rcases S.rule_V (v := h) (z := z) (by rw [S.two]; omega) hz (S.h_ne hz).symm with hh | ⟨a, h1, h2, h3⟩ | ⟨a, h1, h2, h3⟩
  · exact hzn hh.symm
  · rcases S.rest a with rfl | e | e
    · exact h1.ne rfl
    swap
    · exact h3 (S.hi_com hz e h2).symm
    · -- `a` is a private mate of `z`
      have za : 0 < zc x a := zc_pos.2 ⟨z, h3.symm, com_symm h2, hz⟩
      rcases adj_split h1 with p | p
      · have := S.load2 p
        rw [S.load_eq a, oo_one.2 (partner_symm p)] at this
        have := S.mm_ge e
        have : 1 ≤ mm 𝔾 h := Finset.card_pos.2 ⟨a, mem_par.2 p⟩
        omega
      · obtain ⟨t, t1, t2, t3⟩ := h2
        obtain ⟨t', t1', t2', t3'⟩ := p
        obtain rfl := base_private e t1 t1' t3 t3'
        exact hzn (adj_of t1 t2 t2' (S.h_ne hz))
  · rcases S.rest a with rfl | e | e
    · exact h3 rfl
    swap
    · exact S.hi_apart hz e h1
    obtain ⟨t, ht, hht, hat⟩ := h2
    have za : 0 < zc x a := by
      by_contra h0
      obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.1 (not_le.1 hs)
      have key : ∀ u, u ∈ {u ∈ mates 𝔾 h | numBases 𝔾 u = 3} → ∃ s ∈ (basesAt (bases 𝔾) h).erase t, u ∈ s := fun u hu => by
        obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
        obtain ⟨-, s, s1, s2, s3⟩ := mem_mates.1 u1
        refine ⟨s, Finset.mem_erase.2 ⟨?_, mem_basesAt.2 ⟨s1, s2⟩⟩, s3⟩
        rintro rfl
        exact h0 (zc_pos.2 ⟨u, by rintro rfl; omega, ⟨s, ht, hat, s3⟩, u2⟩)
      obtain ⟨s, s1, s2⟩ := key u hu
      obtain ⟨s', s1', s2'⟩ := key w hw
      have c1 : ((basesAt (bases 𝔾) h).erase t).card ≤ 1 := by
        rw [Finset.card_erase_of_mem (mem_basesAt.2 ⟨ht, hht⟩)]
        exact (show numBases 𝔾 h - 1 ≤ 1 by rw [S.two])
      obtain rfl := Finset.card_le_one.1 c1 s s1 s' s1'
      exact huw (S.hi_com (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hw).2
        ⟨s, (mem_basesAt.1 (Finset.mem_erase.1 s1).2).1, s2, s2'⟩)
    have pa : 0 < pp x a := by
      refine pp_pos.2 ⟨z, partner_iff.2 ⟨h1.symm, fun ⟨t', t1, t2, t3⟩ => ?_⟩, hz⟩
      obtain rfl := base_private e t1 ht t2 hat
      exact hzn (adj_of ht t3 hht (S.h_ne hz))
    have := (S.arrow_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, e, za, pa⟩)).2.2.2.2.2
      (zh_one.2 ⟨h3.symm, t, ht, hat, hht⟩)
    omega

end Stars
end OrdinaryStars
