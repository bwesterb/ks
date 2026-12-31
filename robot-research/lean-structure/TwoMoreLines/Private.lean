import TwoMoreLines.Statement
import AtMost36.Rules
import NineRequired.Main

/-!
# A private ray at its degree bound (056i, section 1)

* `target_count`: a private ray `a` with exactly one extra neighbour `v`; then every neighbour of `v` lies in at most `T - 10` of
  the `T` bases.  This is the part of 058, section 4, that 056i uses; here without the assumption of 058 that the system is critical.
* `Covered11.flat`, `Covered11.rules`: every ray in one base or two (027c); the bounds of 031c.
* `centre_near_mate`: section 1 of 056i.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwoMoreLines

open EndPrices
open SharedWinner (basesAt)

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem isRays (h : IsKS x) : Cutting.IsRays x := ⟨h.ne_zero, h.not_parallel⟩

theorem isBase_of {t : Finset V} (ht : t ∈ bases 𝔾) : Exchange.IsBase x t := by
  exact mem_bases.1 ht

/-- The neighbours of a ray: extra ones, and those in a base with it. -/
theorem adj_cases {G : SimpleGraph V} {a b : V} (h : G.Adj a b) : Partner G a b ∨ ∃ t ∈ bases G, a ∈ t ∧ b ∈ t := by
  by_cases hp : Partner G a b
  · exact Or.inl hp
  · right
    by_contra hn
    exact hp (partner_iff.2 ⟨h, hn⟩)

/-- A private ray lies in one base only. -/
theorem base_eq {G : SimpleGraph V} {a : V} (h1 : numBases G a = 1) {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G)
    (as : a ∈ s) (at' : a ∈ t) : s = t :=
  Finset.card_le_one.1 (show (basesAt (bases G) a).card ≤ 1 from h1.le) s (mem_basesAt.2 ⟨hs, as⟩) t (mem_basesAt.2 ⟨ht, at'⟩)

/-- **Rays that point to `v`** (058, section 4).  `a` lies in one base and has one extra neighbour, `v`.  Then every
other neighbour `c` of `v` lies in at most `T - 10` of the `T` bases.  Any system without a colouring. -/
theorem target_count (h : IsKS x) {a v c : V} (h1 : numBases 𝔾 a = 1) (hm : mm 𝔾 a = 1) (hp : Partner 𝔾 a v) (hc : (𝔾).Adj v c)
    (hca : c ≠ a) : numBases 𝔾 c + 10 ≤ (bases 𝔾).card := by
  -- no base contains both `a` and `c`
  have hac : ∀ t ∈ bases 𝔾, a ∈ t → c ∉ t := fun t ht at' ct => hp.2 ⟨c, adj_of ht at' ct hca.symm, hc⟩
  by_contra hlt
  obtain ⟨t0, ht0⟩ : ∃ t0, basesAt (bases 𝔾) a = {t0} := Finset.card_eq_one.1 h1
  have m0 : t0 ∈ bases 𝔾 ∧ a ∈ t0 := mem_basesAt.1 (by rw [ht0]; simp)
  let F := (bases 𝔾).filter fun t => c ∉ t ∧ a ∉ t
  have hF : F.card ≤ 8 := by
    have h2 : (bases 𝔾).filter (fun t => ¬(c ∉ t ∧ a ∉ t)) = basesAt (bases 𝔾) c ∪ basesAt (bases 𝔾) a := by
      ext t; simp only [Finset.mem_filter, Finset.mem_union, mem_basesAt]; tauto
    have h3 := Finset.card_filter_add_card_filter_not (s := bases 𝔾) (fun t => c ∉ t ∧ a ∉ t)
    rw [h2, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun t k1 k2 =>
      hac t (mem_basesAt.1 k1).1 (mem_basesAt.1 k2).2 (mem_basesAt.1 k1).2)] at h3
    unfold numBases at h1 hlt
    show (Finset.filter _ _).card ≤ 8
    omega
  obtain ⟨S, s1, s2, s3⟩ := NineRequired.exists_choice (F := F) (isRays h) (v := c)
    (fun t ht => ⟨isBase_of (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2.1⟩) hF
  have hv : v ∉ S := fun k => s1 v k c s2 hc.1 hc.2
  -- a set that meets the base of `a` too
  obtain ⟨S', u1, u2, u3⟩ : ∃ S' : Set V, S ⊆ S' ∧ (∃ b ∈ t0, b ∈ S') ∧
      ∀ b ∈ S', ∀ d ∈ S', b ≠ d → ⟪x b, x d⟫_ℝ ≠ 0 := by
    by_cases k : ∃ b ∈ t0, b ∈ S
    · exact ⟨S, subset_rfl, k, s1⟩
    push Not at k
    have na : ∀ d ∈ S, a ≠ d → ⟪x a, x d⟫_ℝ ≠ 0 := fun d hd had ho => by
      rcases adj_cases (G := 𝔾) (a := a) (b := d) ⟨had, ho⟩ with q | ⟨t, ht, at', dt⟩
      · have hd' : d = v := Finset.card_le_one.1 (show (partners 𝔾 a).card ≤ 1 from hm.le) d (by simpa [partners] using q) v
          (by simpa [partners] using hp)
        exact hv (hd' ▸ hd)
      · exact k d (base_eq h1 ht m0.1 at' m0.2 ▸ dt) hd
    refine ⟨insert a S, Set.subset_insert _ _, ⟨a, m0.2, Set.mem_insert _ _⟩, ?_⟩
    rintro b (rfl | hb) d (rfl | hd) hbd
    · exact absurd rfl hbd
    · exact na d hd hbd
    · exact fun ho => na b hb hbd.symm (by rwa [real_inner_comm] at ho)
    · exact s1 b hb d hd hbd
  obtain ⟨p, q, r, pq, pr, qr, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable S' u3
  have ht : ({p, q, r} : Finset V) ∈ bases 𝔾 := base_of ⟨pq, o1⟩ ⟨pr, o2⟩ ⟨qr, o3⟩
  have hmiss : ∀ b ∈ ({p, q, r} : Finset V), b ∉ S' := by simp [n1, n2, n3]
  by_cases k1 : c ∈ ({p, q, r} : Finset V)
  · exact hmiss c k1 (u1 s2)
  by_cases k2 : a ∈ ({p, q, r} : Finset V)
  · obtain ⟨b, b1, b2⟩ := u2
    rw [base_eq h1 m0.1 ht m0.2 k2] at b1
    exact hmiss b b1 b2
  · obtain ⟨b, b1, b2⟩ := s3 _ (Finset.mem_filter.2 ⟨ht, k1, k2⟩)
    exact hmiss b b1 (u1 b2)

/-! ### Eleven bases -/

/-- **027c**: every ray lies in one base or in two. -/
theorem Covered11.flat (S : Covered11 x) : Flat 𝔾 := by
  intro v
  obtain ⟨t, ht, hv⟩ := S.covered v
  have h1 : 0 < numBases 𝔾 v := Finset.card_pos.2 ⟨t, mem_basesAt.2 ⟨ht, hv⟩⟩
  have h2 : numBases 𝔾 v ≤ 2 := by
    refine le_trans (le_of_eq ?_) (NineRequired.eleven_flat (isRays S.ks) (F := bases 𝔾) (fun t ht => isBase_of ht) (fun c hc => ?_) S.eleven v)
    · unfold numBases basesAt; rfl
    · obtain ⟨p, q, r, pq, pr, qr, o1, o2, o3, n1, n2, n3⟩ := S.ks.uncolourable c hc
      exact ⟨{p, q, r}, base_of ⟨pq, o1⟩ ⟨pr, o2⟩ ⟨qr, o3⟩, by simp [n1, n2, n3]⟩
  omega

/-- **The bounds of 031c.** -/
theorem Covered11.rules (S : Covered11 x) : AtMost36.Rules 𝔾 := AtMost36.rulesTheorem x S.ks S.flat S.eleven

theorem Covered11.square (S : Covered11 x) : NoSquare 𝔾 := S.rules.square

/-- The other rays of a base are mates. -/
theorem mem_mates {G : SimpleGraph V} {t : Finset V} (ht : t ∈ bases G) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) : b ∈ mates G a := by
  simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨adj_of ht ha hb hab, fun hp => (partner_iff.1 hp).2 ⟨t, ht, ha, hb⟩⟩

theorem mates_adj {G : SimpleGraph V} {a b : V} (h : b ∈ mates G a) : G.Adj a b := by
  simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and] at h; exact h.1

theorem mates_symm {G : SimpleGraph V} {a b : V} (h : b ∈ mates G a) : a ∈ mates G b := by
  simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  exact ⟨h.1.symm, fun hp => h.2 (partner_symm hp)⟩

/-- **Section 1 of 056i.**  A private ray `v` with a centre among its mates and `m = 5 - z` extra neighbours: every other centre is at
a right angle to a mate of `v`.  (Centres in the base of `v` are, trivially, to the other mate.) -/
theorem centre_near_mate (S : Covered11 x) {v : V} (hv : ¬IsShared 𝔾 v) (hz : 1 ≤ zz 𝔾 v) (hm : 5 ≤ zz 𝔾 v + mm 𝔾 v)
    {y : V} (hy : IsShared 𝔾 y) : ∃ h ∈ mates 𝔾 v, (𝔾).Adj y h := by
  have R := S.rules
  have k5 := R.private_ v hv
  have hk : kk 𝔾 v = 5 := by unfold kk at *; omega
  have hq : qq 𝔾 v = 0 := by unfold kk at *; omega
  have noc : ∀ u, Partner 𝔾 v u → ¬IsShared 𝔾 u := fun u hu hs => by
    have : u ∈ {u ∈ partners 𝔾 v | IsShared 𝔾 u} := Finset.mem_filter.2 ⟨by simpa [partners] using hu, hs⟩
    rw [Finset.card_eq_zero.1 hq] at this
    simp at this
  have hvy : v ≠ y := fun e => hv (e ▸ hy)
  -- a centre `c` among the mates
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < {u ∈ mates 𝔾 v | IsShared 𝔾 u}.card from hz)
  obtain ⟨hc, sc⟩ := Finset.mem_filter.1 hc
  by_contra hno
  push Not at hno
  rcases R.ruleV v y hy hvy (by rw [ite_eq_right hv, hk]) with h | ⟨h, hh, vh⟩ | ⟨h, hh, yh⟩
  · rcases adj_cases h with p | ⟨t, ht, vt, yt⟩
    · exact noc y p hy
    · -- `y` is a mate of `v`: the third ray of the base is a mate at a right angle to `y`
      obtain ⟨p, q, vp, vq, pq, rfl⟩ := tri_mem (mem_bases.1 ht) vt
      simp only [Finset.mem_insert, Finset.mem_singleton] at yt
      rcases yt with e | e | e
      · exact hvy e.symm
      · subst e; exact hno q (mem_mates ht (by simp) (by simp) vq.ne) pq
      · subst e; exact hno p (mem_mates ht (by simp) (by simp) vp.ne) pq.symm
  · rcases adj_cases vh with p | ⟨t, ht, vt, h't⟩
    · -- `h` is an extra neighbour of `v`: it points to `v`
      have hs := noc h p
      have h2 := R.pair v h p
      have z1 : 1 ≤ zz 𝔾 h := Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨mates_symm hh, hy⟩⟩
      have m1 : 1 ≤ mm 𝔾 h := Finset.card_pos.2 ⟨v, by simpa [partners] using partner_symm p⟩
      have hm1 : mm 𝔾 h = 1 := by unfold kk at *; omega
      have n1 : numBases 𝔾 h = 1 := by rw [numBases_eq S.flat, ite_eq_right hs]
      have := target_count S.ks n1 hm1 (partner_symm p) (mates_adj hc) (fun e => hs (e ▸ sc))
      rw [numBases_eq S.flat, ite_eq_left sc, S.eleven] at this
      omega
    · exact hno h (mem_mates ht vt h't vh.ne) (mates_adj hh)
  · exact hno h hh yh

end TwoMoreLines
