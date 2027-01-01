import EveryRay.Geometry

/-! # The selection through a pole is independent, and how large it is (par. 1 and 3) -/

open scoped InnerProductSpace
open Classical

namespace EveryRay

open TriangleRules

variable {V : Type} [Fintype V] {x : V → E}

/-! ### Bases and neighbours -/

theorem mem_nb {u y : V} : y ∈ nb x u ↔ (orthGraph x).Adj u y := by simp [nb]

theorem mem_basesAt {u : V} {B : Finset V} : B ∈ basesAt x u ↔ B ∈ bases x ∧ u ∈ B := by simp [basesAt]

theorem mem_extra {u y : V} : y ∈ extra x u ↔ (orthGraph x).Adj u y ∧ ∀ B ∈ basesAt x u, y ∉ B := by
  simp only [extra, Finset.mem_filter, mem_nb, mem_basesAt]; constructor
  · exact fun h => ⟨h.1, fun B hB => h.2 B hB.1 hB.2⟩
  · exact fun h => ⟨h.1, fun B hB hu => h.2 B ⟨hB, hu⟩⟩

theorem base_mem {a b c : V} (ab : (orthGraph x).Adj a b) (ac : (orthGraph x).Adj a c) (bc : (orthGraph x).Adj b c) :
    ({a, b, c} : Finset V) ∈ basesAt x a := by
  rw [mem_basesAt, bases, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
  exact ⟨⟨ab, ac, bc⟩, by simp⟩

/-- A base at `u` is `u` with two more rays. -/
theorem base_eq {u : V} {B : Finset V} (h : B ∈ basesAt x u) :
    ∃ q q', B = {u, q, q'} ∧ (orthGraph x).Adj u q ∧ (orthGraph x).Adj u q' ∧ (orthGraph x).Adj q q' := by
  rw [mem_basesAt, bases, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at h
  obtain ⟨⟨a, b, c, ab, ac, bc, rfl⟩, hu⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨b, c, rfl, ab, ac, bc⟩
  · exact ⟨a, c, by ext; simp; tauto, ab.symm, bc, ac⟩
  · exact ⟨a, b, by ext; simp; tauto, ac.symm, bc.symm, ab⟩

theorem base_adj {u y : V} {B : Finset V} (h : B ∈ basesAt x u) (hy : y ∈ B) (n : y ≠ u) : (orthGraph x).Adj u y := by
  obtain ⟨q, q', rfl, a, b, c⟩ := base_eq h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact absurd rfl n
  · exact a
  · exact b

/-- The base at `u` through a second ray `y` is unique. -/
theorem IsRays.base_unique (h : IsRays x) {u y : V} {B C : Finset V} (hB : B ∈ basesAt x u) (hC : C ∈ basesAt x u)
    (yB : y ∈ B) (yC : y ∈ C) (n : y ≠ u) : B = C := by
  have aux : ∀ D ∈ basesAt x u, y ∈ D → ∃ z, D = {u, y, z} ∧ (orthGraph x).Adj u z ∧ (orthGraph x).Adj y z := by
    intro D hD yD
    obtain ⟨q, q', rfl, a, b, c⟩ := base_eq hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at yD
    rcases yD with rfl | rfl | rfl
    · exact absurd rfl n
    · exact ⟨q', rfl, b, c⟩
    · exact ⟨q, by ext; simp; tauto, a, c.symm⟩
  obtain ⟨z, rfl, a, b⟩ := aux B hB yB
  obtain ⟨z', rfl, a', b'⟩ := aux C hC yC
  rw [h.one_perp n.symm a.symm.2 b.symm.2 a'.symm.2 b'.symm.2]

/-- The third member. -/
theorem IsRays.third_mem (h : IsRays x) {u y z : V} {B : Finset V} (hB : B ∈ basesAt x u) (yB : y ∈ B) (n : y ≠ u)
    (uz : (orthGraph x).Adj u z) (yz : (orthGraph x).Adj y z) : z ∈ B := by
  have := base_mem (base_adj hB yB n) uz yz
  rw [h.base_unique hB this yB (by simp) n]; simp

/-- In the plane of `u` the squared cosines with a perpendicular pair add up to 1. -/
theorem IsRays.plane (h : IsRays x) {u q q' p : V} (uq : (orthGraph x).Adj u q) (uq' : (orthGraph x).Adj u q')
    (qq' : (orthGraph x).Adj q q') (up : (orthGraph x).Adj u p) : ⟪x p, x q⟫_ℝ ^ 2 + ⟪x p, x q'⟫_ℝ ^ 2 = 1 := by
  have := (h.frame uq uq' qq').inner (x p) (x p)
  rw [h.self, up.symm.2] at this; linarith

/-! ### Choosing one of every conflicting pair -/

/-- A set of candidates around the pole `p` in which conflicts are disjoint pairs, each inside one arm. -/
structure Good (x : V → E) (p : V) (A : Finset V) : Prop where
  not_mem : p ∉ A
  nonadj : ∀ y ∈ A, ¬(orthGraph x).Adj p y
  arm : ∀ y ∈ A, ∀ z ∈ A, (orthGraph x).Adj y z → ∀ u, (orthGraph x).Adj p u → (orthGraph x).Adj u y → (orthGraph x).Adj u z
  one : ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A, (orthGraph x).Adj y z → (orthGraph x).Adj y w → z = w

/-- `S` is a choice from the candidates `A` with the pole: independent, and a candidate is left out
only for a perpendicular one that is at least as heavy. -/
structure Choice (x : V → E) (p : V) (A : Finset V) (w : V → ℕ) (S : Finset V) : Prop where
  indep : Indep x S
  pole : p ∈ S
  sub : ∀ y ∈ S, y = p ∨ y ∈ A
  heavy : ∀ y ∈ A, y ∉ S → ∃ z ∈ S, z ∈ A ∧ (orthGraph x).Adj y z ∧ w y ≤ w z

theorem Good.choice {p : V} {A : Finset V} (g : Good x p A) (w : V → ℕ) : ∃ S, Choice x p A w S := by
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let key : V → ℕ := fun y => w y * n + e y
  have lt : ∀ y, (e y : ℕ) < n := fun y => (e y).2
  have inj : ∀ y z, key y = key z → y = z := by
    intro y z hyz
    have h1 : key y % n = key z % n := by rw [hyz]
    simp only [key, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (lt _)] at h1
    exact e.injective (Fin.ext h1)
  have mono : ∀ y z, key y < key z → w y ≤ w z := by
    intro y z hyz
    by_contra hc
    have hc : w z + 1 ≤ w y := by omega
    have := Nat.mul_le_mul_right n hc
    have := lt z
    simp only [key] at hyz
    rw [add_mul] at *
    omega
  refine ⟨insert p (A.filter fun y => ∀ z ∈ A, (orthGraph x).Adj y z → key z < key y), ?_, by simp, ?_, ?_⟩
  · intro y hy z hz a
    simp only [Finset.mem_insert, Finset.mem_filter] at hy hz
    rcases hy with rfl | ⟨hy, hy'⟩ <;> rcases hz with rfl | ⟨hz, hz'⟩
    · exact a.ne rfl
    · exact g.nonadj _ hz a
    · exact g.nonadj _ hy a.symm
    · exact lt_asymm (hy' z hz a) (hz' y hy a.symm)
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_filter] at hy; tauto
  · intro y hy hn
    simp only [Finset.mem_insert, Finset.mem_filter, not_or, not_and] at hn
    have := hn.2 hy
    push Not at this
    obtain ⟨z, hz, yz, hk⟩ := this
    have hk' : key y < key z := lt_of_le_of_ne hk fun h => yz.ne (inj _ _ h)
    refine ⟨z, ?_, hz, yz, mono _ _ hk'⟩
    simp only [Finset.mem_insert, Finset.mem_filter]
    refine Or.inr ⟨hz, fun t ht zt => ?_⟩
    rw [g.one z hz t ht y hy zt yz.symm]; exact hk'

/-- The chosen rays on one arm: at least one of every perpendicular pair without the pole, and all
the candidates among the extra neighbours. -/
theorem Good.arm_card (h : IsRays x) {p u : V} {A S : Finset V} (g : Good x p A) {w : V → ℕ} (c : Choice x p A w S)
    (hA : ∀ y, y ≠ p → Close x p y → (orthGraph x).Adj u y → y ∈ A) (pu : (orthGraph x).Adj p u) :
    ((basesAt x u).filter fun B => p ∉ B).card + ((extra x u).filter fun y => y ∈ A).card ≤
      (S.filter fun y => y ≠ p ∧ (orthGraph x).Adj u y).card := by
  have key : ∀ B ∈ (basesAt x u).filter (fun B => p ∉ B), ∃ y, y ∈ B ∧ y ≠ u ∧ y ∈ S := by
    intro B hB
    obtain ⟨hB, pB⟩ := Finset.mem_filter.1 hB
    have : ∃ y ∈ B, y ≠ u ∧ y ∈ A := by
      obtain ⟨q, q', rfl, a, b, cc⟩ := base_eq hB
      have e := h.plane a b cc pu.symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at pB
      by_cases hq : Close x p q
      · exact ⟨q, by simp, a.ne', hA q (Ne.symm pB.2.1) hq a⟩
      · refine ⟨q', by simp, b.ne', hA q' (Ne.symm pB.2.2) ?_ b⟩
        unfold Close at hq ⊢; linarith
    obtain ⟨y, yB, yu, yA⟩ := this
    by_cases yS : y ∈ S
    · exact ⟨y, yB, yu, yS⟩
    · obtain ⟨z, zS, zA, yz, -⟩ := c.heavy y yA yS
      have uz := g.arm y yA z zA yz u pu (base_adj hB yB yu)
      exact ⟨z, h.third_mem hB yB yu uz yz, uz.ne', zS⟩
  haveI : Nonempty V := ⟨p⟩
  choose! f hf using key
  rw [← Finset.card_image_of_injOn (s := (basesAt x u).filter fun B => p ∉ B) (f := f), ← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro y hy
    rw [Finset.mem_union] at hy
    rw [Finset.mem_filter]
    rcases hy with hy | hy
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨h1, h2, h3⟩ := hf B hB
      obtain ⟨hB, pB⟩ := Finset.mem_filter.1 hB
      exact ⟨h3, fun h' => pB (h' ▸ h1), base_adj hB h1 h2⟩
    · obtain ⟨hy, yA⟩ := Finset.mem_filter.1 hy
      obtain ⟨uy, hn⟩ := mem_extra.1 hy
      refine ⟨?_, fun h' => g.not_mem (h' ▸ yA), uy⟩
      by_contra yS
      obtain ⟨z, zS, zA, yz, -⟩ := c.heavy y yA yS
      have uz := g.arm y yA z zA yz u pu uy
      exact hn _ (base_mem uy uz yz) (by simp)
  · rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hy
    exact (mem_extra.1 (Finset.mem_filter.1 hy').1).2 B (Finset.mem_filter.1 hB).1 (hf B hB).1
  · intro B hB C hC e
    have hB := Finset.mem_coe.1 hB
    have hC := Finset.mem_coe.1 hC
    obtain ⟨h1, h2, -⟩ := hf B hB
    obtain ⟨h1', -, -⟩ := hf C hC
    rw [← e] at h1'
    exact h.base_unique (Finset.mem_filter.1 hB).1 (Finset.mem_filter.1 hC).1 h1 h1' h2

/-- Arms have no ray in common, so the numbers on the arms add up. -/
theorem arms_card (h : IsRays x) {p : V} {S R : Finset V} (pS : p ∈ S)
    (hR : R ⊆ S) (hp : p ∉ R) (ha : ∀ y ∈ R, ∀ u, ¬((orthGraph x).Adj p u ∧ (orthGraph x).Adj u y)) :
    1 + ∑ u ∈ nb x p, (S.filter fun y => y ≠ p ∧ (orthGraph x).Adj u y).card + R.card ≤ S.card := by
  rw [← Finset.card_biUnion]
  · have : ({p} ∪ ((nb x p).biUnion fun u => S.filter fun y => y ≠ p ∧ (orthGraph x).Adj u y)) ∪ R ⊆ S := by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_filter] at hy
      rcases hy with (rfl | ⟨u, -, hy, -⟩) | hy
      · exact pS
      · exact hy
      · exact hR hy
    have := Finset.card_le_card this
    rwa [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_singleton] at this
    · rw [Finset.disjoint_left]; intro y hy hy'
      simp only [Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_filter] at hy hy'
      obtain ⟨u, -, -, n, -⟩ := hy'; exact n hy
    · rw [Finset.disjoint_left]; intro y hy hy'
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_filter, mem_nb] at hy
      rcases hy with rfl | ⟨u, pu, -, -, uy⟩
      · exact hp hy'
      · exact ha y hy' u ⟨pu, uy⟩
  · intro u hu v hv uv
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_filter] at hy hy'
    have hu := mem_nb.1 (Finset.mem_coe.1 hu)
    have hv := mem_nb.1 (Finset.mem_coe.1 hv)
    exact uv (h.one_perp (Ne.symm hy.2.1) hu.symm.2 hy.2.2.2 hv.symm.2 hy'.2.2.2)

/-! ### The two sets of candidates -/

/-- All rays within 45 degrees (closed) of the pole. -/
noncomputable def cap (x : V → E) (p : V) : Finset V := Finset.univ.filter fun y => y ≠ p ∧ Close x p y

/-- All rays in reach on the arms. -/
noncomputable def reached (x : V → E) (p : V) : Finset V := Finset.univ.filter fun y => ∃ u, Reach x p u y

theorem mem_cap {p y : V} : y ∈ cap x p ↔ y ≠ p ∧ Close x p y := by simp [cap]
theorem mem_reached {p y : V} : y ∈ reached x p ↔ ∃ u, Reach x p u y := by simp [reached]

theorem IsRays.good_cap (h : IsRays x) (p : V) : Good x p (cap x p) where
  not_mem := by simp [cap]
  nonadj := by
    intro y hy a
    have := (mem_cap.1 hy).2
    unfold Close at this
    rw [a.2] at this; norm_num at this
  arm := by
    intro y hy z hz yz u pu uy
    have hn : u ≠ z := by
      rintro rfl
      have := (mem_cap.1 hz).2
      unfold Close at this
      rw [pu.2] at this; norm_num at this
    refine ⟨hn, ?_⟩
    rw [real_inner_comm]
    exact same_arm (h.unit p) (h.unit y) (h.unit z) yz.2 (mem_cap.1 hy).2 (mem_cap.1 hz).2 pu.2 uy.symm.2
  one := by
    intro y hy z hz w hw yz yw
    by_contra n
    obtain ⟨r, hr⟩ := one_partner (h.unit p) (h.unit y) (h.unit z) (h.unit w) yz.2 yw.2
      (mem_cap.1 hy).2 (mem_cap.1 hz).2 (mem_cap.1 hw).2
    exact h.not_parallel z w n r hr

theorem IsRays.good_reached (h : IsRays x) (p : V) : Good x p (reached x p) := by
  have arm : ∀ y ∈ reached x p, ∀ z ∈ reached x p, (orthGraph x).Adj y z →
      ∀ u, (orthGraph x).Adj p u → (orthGraph x).Adj u y → (orthGraph x).Adj u z := by
    intro y hy z hz yz u pu uy
    obtain ⟨a, ha⟩ := mem_reached.1 hy
    obtain ⟨b, hb⟩ := mem_reached.1 hz
    have e : a = b := by
      by_contra n; exact h.reach_compat ha hb n yz.2
    have e' : u = a := h.one_perp (Ne.symm ha.2.2.1) pu.symm.2 uy.2 ha.1.symm.2 ha.2.1.2
    rw [e', e]; exact hb.2.1
  refine ⟨?_, ?_, arm, ?_⟩
  · intro hp; obtain ⟨u, hu⟩ := mem_reached.1 hp; exact hu.2.2.1 rfl
  · intro y hy a; obtain ⟨u, hu⟩ := mem_reached.1 hy; exact hu.2.2.2.1 a.2
  · intro y hy z hz w hw yz yw
    obtain ⟨u, hu⟩ := mem_reached.1 hy
    exact h.one_perp hu.2.1.ne (arm y hy z hz yz u hu.1 hu.2.1).symm.2 yz.symm.2
      (arm y hy w hw yw u hu.1 hu.2.1).symm.2 yw.symm.2

/-- **(2) with the remote rays.**  For every pole there is an independent selection, all within 45
degrees, with at least `1 + Σ b(u,p) + R_p` rays. -/
theorem IsRays.select_remote (h : IsRays x) (p : V) :
    ∃ S, Indep x S ∧ p ∈ S ∧ (∀ y ∈ S, Close x p y) ∧ 1 + ∑ u ∈ nb x p, arm x p u + remoteGain x p ≤ S.card := by
  have g := h.good_cap p
  obtain ⟨S, c⟩ := g.choice fun _ => 0
  refine ⟨S, c.indep, c.pole, ?_, ?_⟩
  · intro y hy
    rcases c.sub y hy with rfl | hy
    · unfold Close; rw [h.self]; norm_num
    · exact (mem_cap.1 hy).2
  have h1 := arms_card h (R := S.filter fun y => y ∈ remote x p) c.pole (Finset.filter_subset _ _)
    (by simp [remote]) (by
      intro y hy u; exact (Finset.mem_filter.1 (Finset.mem_filter.1 hy).2).2.2.2 u)
  have h2 : ∑ u ∈ nb x p, arm x p u ≤ ∑ u ∈ nb x p, (S.filter fun y => y ≠ p ∧ (orthGraph x).Adj u y).card := by
    apply Finset.sum_le_sum
    intro u hu
    have := g.arm_card h c (u := u) (fun y n hc _ => mem_cap.2 ⟨n, hc⟩) (mem_nb.1 hu)
    simpa only [mem_cap, arm] using this
  have h3 : remoteGain x p ≤ (S.filter fun y => y ∈ remote x p).card := by
    unfold remoteGain
    have rA : ∀ y ∈ remote x p, y ∈ cap x p := fun y hy =>
      mem_cap.2 ⟨(Finset.mem_filter.1 hy).2.1, (Finset.mem_filter.1 hy).2.2.1⟩
    have e : (remote x p).card = (S.filter fun y => y ∈ remote x p).card + ((remote x p).filter fun y => y ∉ S).card := by
      rw [← Finset.card_filter_add_card_filter_not (s := remote x p) (fun y => y ∈ S)]
      congr 2; ext y; simp [and_comm]
    have key : ∀ y ∈ (remote x p).filter (fun y => y ∉ S), ∃ z, z ∈ S ∧ z ∈ remote x p ∧ (orthGraph x).Adj y z := by
      intro y hy
      obtain ⟨hy, yS⟩ := Finset.mem_filter.1 hy
      obtain ⟨z, zS, zA, yz, -⟩ := c.heavy y (rA y hy) yS
      refine ⟨z, zS, ?_, yz⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_cap.1 zA).1, (mem_cap.1 zA).2, fun u hu => ?_⟩
      exact (Finset.mem_filter.1 hy).2.2.2 u ⟨hu.1, g.arm z zA y (rA y hy) yz.symm u hu.1 hu.2⟩
    haveI : Nonempty V := ⟨p⟩
    choose! f hf using key
    have : ((remote x p).filter fun y => y ∉ S).card ≤
        (((remote x p).powersetCard 2).filter fun s => ∀ y ∈ s, ∀ z ∈ s, y ≠ z → (orthGraph x).Adj y z).card := by
      apply Finset.card_le_card_of_injOn (fun y => {y, f y})
      · intro y hy
        have hy := Finset.mem_coe.1 hy
        obtain ⟨-, h2, h3⟩ := hf y hy
        obtain ⟨hy, yS⟩ := Finset.mem_filter.1 hy
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.card_pair h3.ne]
        refine ⟨⟨by intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption, rfl⟩, ?_⟩
        intro a ha b hb n
        simp at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl n
        · exact h3
        · exact h3.symm
        · exact absurd rfl n
      · intro y hy z hz e
        have hy := Finset.mem_coe.1 hy
        have hz := Finset.mem_coe.1 hz
        have e : ({y, f y} : Finset V) = {z, f z} := e
        have : y ∈ ({z, f z} : Finset V) := by rw [← e]; simp
        simp at this
        rcases this with h' | h'
        · exact h'
        · exact absurd (h' ▸ (hf z hz).1) (Finset.mem_filter.1 hy).2
    omega
  omega

/-- **(2) with the wider choice.**  For every pole there is an independent selection with at least
`1 + Σ b(u,p) + L_p` rays. -/
theorem IsRays.select_wider (h : IsRays x) (p : V) :
    ∃ S, Indep x S ∧ p ∈ S ∧ 1 + ∑ u ∈ nb x p, arm x p u + wider x p ≤ S.card := by
  have g := h.good_reached p
  obtain ⟨S, c⟩ := g.choice fun _ => 0
  refine ⟨S, c.indep, c.pole, ?_⟩
  have h1 := arms_card h (R := ∅) c.pole (Finset.empty_subset _) (by simp) (by simp)
  have h2 : ∑ u ∈ nb x p, arm x p u + wider x p ≤
      ∑ u ∈ nb x p, (S.filter fun y => y ≠ p ∧ (orthGraph x).Adj u y).card := by
    unfold wider
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u hu
    have pu := mem_nb.1 hu
    have := g.arm_card h c (u := u) (fun y n hc uy => mem_reached.2 ⟨u, h.reach_of_close pu uy n hc⟩) pu
    refine le_trans ?_ this
    unfold arm
    rw [add_assoc, ← Finset.card_union_of_disjoint]
    · gcongr
      intro y hy
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hy
      rw [Finset.mem_filter]
      rcases hy with ⟨hy, n, hc⟩ | ⟨hy, -, hr⟩
      · exact ⟨hy, mem_reached.2 ⟨u, h.reach_of_close pu (mem_extra.1 hy).1 n hc⟩⟩
      · exact ⟨hy, mem_reached.2 ⟨u, hr⟩⟩
    · rw [Finset.disjoint_left]; intro y hy hy'
      exact (Finset.mem_filter.1 hy').2.1 (Finset.mem_filter.1 hy).2.2
  simp only [Finset.card_empty] at h1
  omega

end EveryRay
