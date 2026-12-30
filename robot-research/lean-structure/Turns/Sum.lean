import Turns.Rays

/-! # Inequality (3): one term per ray; the sum over low rays -/

open scoped InnerProductSpace
open TriangleRules Classical

namespace Turns

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {c : ℝ}

/-! ### The numbers `D` -/

theorem D_nonneg (y m : V) : 0 ≤ D x T y m := by
  apply Real.sInf_nonneg
  rintro r ⟨B, -, -, -, u, -, -, rfl⟩
  exact cosTwoSq_nonneg _ _

/-- `D` is attained. -/
theorem D_attained [Fintype V] (hT : Bases x T) {y m : V} (h : Eligible x T m y) :
    ∃ B ∈ T, y ∈ B ∧ m ∉ B ∧ ∃ u ∈ B, u ≠ y ∧ D x T y m = cosTwoSq x m u := by
  have hf : {r | ∃ B ∈ T, y ∈ B ∧ m ∉ B ∧ ∃ u ∈ B, u ≠ y ∧ r = cosTwoSq x m u}.Finite := by
    refine (Set.finite_range fun u : V => cosTwoSq x m u).subset ?_
    rintro r ⟨B, -, -, -, u, -, -, rfl⟩
    exact ⟨u, rfl⟩
  have hn : {r | ∃ B ∈ T, y ∈ B ∧ m ∉ B ∧ ∃ u ∈ B, u ≠ y ∧ r = cosTwoSq x m u}.Nonempty := by
    obtain ⟨-, B, hB, hy, hm⟩ := h
    obtain ⟨u, hu, huy⟩ := Finset.exists_mem_ne (by rw [(hT B hB).card_eq]; norm_num) y
    exact ⟨_, B, hB, hy, hm, u, hu, huy, rfl⟩
  exact hn.csInf_mem hf

/-- For a ray `y` orthogonal to a ray `m` of a base: coordinates along the two mates of `m`. -/
theorem coords (h0 : ∀ v, x v ≠ 0) {B : Finset V} (hB : (orthGraph x).IsNClique 3 B) {m a b : V}
    (hm : m ∈ B) (ha : a ∈ B) (hb : b ∈ B) (am : a ≠ m) (bm : b ≠ m) (ab : a ≠ b) {y z : V}
    (hy : ⟪x y, x m⟫_ℝ = 0) :
    ⟪nx x y, nx x a⟫_ℝ * ⟪nx x z, nx x a⟫_ℝ + ⟪nx x y, nx x b⟫_ℝ * ⟪nx x z, nx x b⟫_ℝ =
      ⟪nx x y, nx x z⟫_ℝ := by
  obtain ⟨d, hd⟩ := exists_list hB
  obtain ⟨f, hf⟩ := frame h0 hd
  obtain ⟨i, rfl⟩ := (hd.mem _).1 hm
  obtain ⟨j, rfl⟩ := (hd.mem _).1 ha
  obtain ⟨k, rfl⟩ := (hd.mem _).1 hb
  have hji : j ≠ i := fun e => am (by rw [e])
  have hki : k ≠ i := fun e => bm (by rw [e])
  have hjk : j ≠ k := fun e => ab (by rw [e])
  have e : ∀ g : Fin 3 → ℝ, ∑ l, g l = g i + g j + g k := by
    intro g; rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | (simp; try ring)
  have s := f.sum_inner_mul_inner (nx x y) (nx x z)
  simp only [hf] at s
  rw [e, nx_zero hy, real_inner_comm (nx x z) (nx x (d j)), real_inner_comm (nx x z) (nx x (d k))] at s
  linarith

/-- Which mate is named in a turn is of no importance: `cos² 2θ` is the same for both. -/
theorem mate_irrelevant (h0 : ∀ v, x v ≠ 0) {B : Finset V} (hB : (orthGraph x).IsNClique 3 B)
    {m a b : V} (hm : m ∈ B) (ha : a ∈ B) (hb : b ∈ B) (am : a ≠ m) (bm : b ≠ m) {y : V}
    (hy : ⟪x y, x m⟫_ℝ = 0) : cosTwoSq x y a = cosTwoSq x y b := by
  by_cases ab : a = b
  · rw [ab]
  have := coords h0 hB hm ha hb am bm ab (z := y) hy
  rw [real_inner_self_eq_norm_sq, nx_norm h0, ← sq, ← sq, nx_sq, nx_sq] at this
  unfold cosTwoSq
  linear_combination 4 * (cosSq x y a - cosSq x y b) * this

/-! ### A matching at every ray -/

theorem matching_sum {m : V} {M : Finset (V × V)} (h : IsMatching x T m M) (f : V → ℝ)
    (hf : ∀ v, 0 ≤ f v) {S : Finset V} (hS : ∀ y, Eligible x T m y → y ∈ S) :
    ∑ p ∈ M, (f p.1 + f p.2) ≤ ∑ y ∈ S, f y := by
  have i1 : Set.InjOn Prod.fst (M : Set (V × V)) := by
    intro p hp q hq e; by_contra hne; exact (h.2 p hp q hq hne).1 e
  have i2 : Set.InjOn Prod.snd (M : Set (V × V)) := by
    intro p hp q hq e; by_contra hne; exact (h.2 p hp q hq hne).2.2.2 e
  have hd : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h2
    by_cases hpq : p = q
    · subst hpq; exact (h.1 p hp).2.2.1 e.symm
    · exact (h.2 p hp q hq hpq).2.1 e.symm
  rw [Finset.sum_add_distrib, ← Finset.sum_image (f := f) i1, ← Finset.sum_image (f := f) i2,
    ← Finset.sum_union hd]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hf _
  intro a ha
  rcases Finset.mem_union.1 ha with ha | ha <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
  · exact hS _ (h.1 p hp).1
  · exact hS _ (h.1 p hp).2.1

/-- The theorem on turns, for one matching at every ray and the least penalties. -/
theorem turns_matching [Fintype V] (hc : Admissible c) (hx : BowTies.IsRays x) (hT : Bases x T)
    (M : V → Finset (V × V)) (hM : ∀ m, IsMatching x T m (M m)) :
    ∑ m, ∑ p ∈ M m, max 0 (1 / 3 - 2 * cosSq x p.1 p.2 - c * (D x T p.1 m + D x T p.2 m)) ≤
      untouched x T / 3 := by
  have ex : ∀ y m : V, ∃ Bu : Finset V × V, Eligible x T m y →
      Bu.1 ∈ T ∧ y ∈ Bu.1 ∧ m ∉ Bu.1 ∧ Bu.2 ∈ Bu.1 ∧ Bu.2 ≠ y ∧ D x T y m = cosTwoSq x m Bu.2 := by
    intro y m
    by_cases h : Eligible x T m y
    · obtain ⟨B, h1, h2, h3, u, h4, h5, h6⟩ := D_attained hT h
      exact ⟨(B, u), fun _ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨(∅, y), fun h' => absurd h' h⟩
  choose g hg using ex
  let mk : (_ : V) × (V × V) → Turn V := fun s =>
    ⟨s.2.1, s.1, s.2.2, (g s.2.1 s.1).1, (g s.2.2 s.1).1, (g s.2.1 s.1).2, (g s.2.2 s.1).2⟩
  have hmk : Function.Injective mk := by
    rintro ⟨m, y, z⟩ ⟨m', y', z'⟩ h
    simp only [mk, Turn.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    rfl
  have key := turns_weak hc hx hT ((Finset.univ.sigma M).image mk) (by
      intro p hp
      obtain ⟨⟨m, y, z⟩, hs, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨h1, h2, -, h4⟩ := (hM m).1 (y, z) (Finset.mem_sigma.1 hs).2
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hg y m h1
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hg z m h2
      exact ⟨h1.1, h2.1, h4, a1, b1, a2, b2, a4, b4, a5, b5⟩) (by
      intro p hp q hq hpq he
      obtain ⟨⟨m, y, z⟩, hs, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨⟨m', y', z'⟩, hs', rfl⟩ := Finset.mem_image.1 hq
      obtain rfl : m = m' := hpq
      have he' : s(y, z) = s(y', z') := he
      have : (y, z) = (y', z') := by
        by_contra hne
        obtain ⟨k1, k2, -, -⟩ := (hM m).2 _ (Finset.mem_sigma.1 hs).2 _ (Finset.mem_sigma.1 hs').2 hne
        rcases Sym2.eq_iff.1 he' with ⟨e, -⟩ | ⟨e, -⟩
        exacts [k1 e, k2 e]
      rw [this])
  rw [Finset.sum_image fun _ _ _ _ h => hmk h, Finset.sum_sigma] at key
  refine le_of_eq_of_le (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p hp => ?_) key
  obtain ⟨h1, h2, -, -⟩ := (hM m).1 p hp
  simp only [mk, Turn.term]
  rw [(hg p.1 m h1).2.2.2.2.2, (hg p.2 m h2).2.2.2.2.2,
    add_comm (cosTwoSq x m (g p.1 m).2)]

theorem raySum (hc : Admissible c) : RaySum c := by
  intro V _ x T hx hT
  have hc0 : 0 ≤ c := by linarith [admissible_ge hc]
  have ex : ∀ m, ∃ M, IsMatching x T m M ∧
      best x T m = ∑ p ∈ M, max 0 (1 / 3 - 2 * cosSq x p.1 p.2) := by
    intro m
    have hf : {r | ∃ M, IsMatching x T m M ∧
        r = ∑ p ∈ M, max 0 (1 / 3 - 2 * cosSq x p.1 p.2)}.Finite := by
      refine (Set.finite_range fun M : Finset (V × V) =>
        ∑ p ∈ M, max 0 (1 / 3 - 2 * cosSq x p.1 p.2)).subset ?_
      rintro r ⟨M, -, rfl⟩
      exact ⟨M, rfl⟩
    have hn : {r | ∃ M, IsMatching x T m M ∧
        r = ∑ p ∈ M, max 0 (1 / 3 - 2 * cosSq x p.1 p.2)}.Nonempty :=
      ⟨_, ∅, ⟨by simp, by simp⟩, rfl⟩
    exact hn.csSup_mem hf
  choose M hM hb using ex
  refine le_trans ?_ (turns_matching hc hx hT M hM)
  have sw : ∑ m, ∑ v with Eligible x T v m, D x T m v = ∑ m, ∑ y with Eligible x T m y, D x T y m :=
    Finset.sum_comm' (by simp)
  have one : ∀ m, best x T m - c * ∑ y with Eligible x T m y, D x T y m ≤
      ∑ p ∈ M m, max 0 (1 / 3 - 2 * cosSq x p.1 p.2 - c * (D x T p.1 m + D x T p.2 m)) := by
    intro m
    have h1 := matching_sum (hM m) (fun y => D x T y m) (fun y => D_nonneg y m)
      (S := Finset.univ.filter fun y => Eligible x T m y) (by simp)
    have h2 := mul_le_mul_of_nonneg_left h1 hc0
    rw [hb m]
    refine le_trans (sub_le_sub_left h2 _) ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have h3 : 0 ≤ c * (D x T p.1 m + D x T p.2 m) :=
      mul_nonneg hc0 (add_nonneg (D_nonneg _ _) (D_nonneg _ _))
    rcases le_total 0 (1 / 3 - 2 * cosSq x p.1 p.2) with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)
  calc _ = ∑ m, (best x T m - c * ∑ y with Eligible x T m y, D x T y m) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sw]
    _ ≤ _ := Finset.sum_le_sum fun m _ => one m

/-! ### Low rays -/

/-- Two directions in the plane, not in the same open quarter: `cos² 2α + cos² 2β ≥ min (1, 2 cos² (α - β))`. -/
theorem quarters {y1 y2 z1 z2 : ℝ} (hy : y1 ^ 2 + y2 ^ 2 = 1) (hz : z1 ^ 2 + z2 ^ 2 = 1)
    (h : (y1 * y2) * (z1 * z2) ≤ 0) :
    min 1 (2 * (y1 * z1 + y2 * z2) ^ 2) ≤ (1 - 2 * y1 ^ 2) ^ 2 + (1 - 2 * z1 ^ 2) ^ 2 := by
  obtain ⟨P, hP⟩ : ∃ P, P = 1 - 2 * y1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 - 2 * z1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (y1 * y2) * (z1 * z2) := ⟨_, rfl⟩
  rw [← hP, ← hQ]
  rw [← hw] at h
  have a1 : y1 ^ 2 = (1 - P) / 2 := by linarith
  have a2 : y2 ^ 2 = (1 + P) / 2 := by linarith
  have b1 : z1 ^ 2 = (1 - Q) / 2 := by linarith
  have b2 : z2 ^ 2 = (1 + Q) / 2 := by linarith
  have e : 2 * (y1 * z1 + y2 * z2) ^ 2 = 1 + P * Q + 4 * w := by
    have : 2 * (y1 * z1 + y2 * z2) ^ 2 = 2 * (y1 ^ 2 * z1 ^ 2) + 2 * (y2 ^ 2 * z2 ^ 2) + 4 * w := by
      rw [hw]; ring
    rw [this, a1, a2, b1, b2]; ring
  have w2 : 16 * w ^ 2 = (1 - P ^ 2) * (1 - Q ^ 2) := by
    have : w ^ 2 = y1 ^ 2 * y2 ^ 2 * (z1 ^ 2 * z2 ^ 2) := by rw [hw]; ring
    rw [this, a1, a2, b1, b2]; ring
  by_cases hk : 1 ≤ P ^ 2 + Q ^ 2
  · exact (min_le_left _ _).trans hk
  · push Not at hk
    refine (min_le_right _ _).trans ?_
    rw [e]
    have : 1 - P ^ 2 - Q ^ 2 + P * Q ≤ -4 * w := by
      refine le_of_sq_le_sq ?_ (by linarith)
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - P ^ 2 - Q ^ 2) (sq_nonneg (P - Q))]
    linarith

theorem extra_comm {u v : V} (h : Extra x T u v) : Extra x T v u :=
  ⟨(real_inner_comm _ _).trans h.1, fun B hB hv hu => h.2 B hB hu hv⟩

theorem lowSum (hc : Admissible c) : LowSum c := by
  intro V _ x T hx hT'
  have hT : Bases x T := fun B hB => (hT' B).1 hB
  have hc0 : 0 ≤ c := by linarith [admissible_ge hc]
  have h0 := hx.ne_zero
  have mex : ∀ {u v : V}, v ∈ extras x T u ↔ Extra x T u v := by intro u v; simp [extras]
  have mL : ∀ {m : V}, m ∈ lowTurns x T ↔
      Low x T m ∧ (extras x T m).card = 2 ∧ ∀ v ∈ extras x T m, Low x T v := by
    intro m; simp [lowTurns]
  -- the two extra neighbours
  have ex : ∀ m, ∃ yz : V × V, m ∈ lowTurns x T → yz.1 ≠ yz.2 ∧ extras x T m = {yz.1, yz.2} := by
    intro m
    by_cases h : m ∈ lowTurns x T
    · obtain ⟨y, z, h1, h2⟩ := Finset.card_eq_two.1 (mL.1 h).2.1
      exact ⟨(y, z), fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(m, m), fun h' => absurd h' h⟩
  choose e he using ex
  have elig : ∀ m ∈ lowTurns x T, ∀ y ∈ extras x T m, Eligible x T m y := by
    intro m hm y hy
    obtain ⟨B, ⟨hB, hyB⟩, -⟩ := ((mL.1 hm).2.2 y hy).1
    exact ⟨(mex.1 hy).1, B, hB, hyB, fun hmB => (mex.1 hy).2 B hB hmB hyB⟩
  have elig' : ∀ m ∈ lowTurns x T, ∀ y ∈ extras x T m, Eligible x T y m := by
    intro m hm y hy
    obtain ⟨B, ⟨hB, hmB⟩, -⟩ := (mL.1 hm).1.1
    exact ⟨(extra_comm (mex.1 hy)).1, B, hB, hmB, (mex.1 hy).2 B hB hmB⟩
  let M : V → Finset (V × V) := fun m => if m ∈ lowTurns x T then {e m} else ∅
  have hM : ∀ m, IsMatching x T m (M m) := by
    intro m
    by_cases hm : m ∈ lowTurns x T
    swap
    · simp only [M, ite_eq_right hm]; exact ⟨by simp, by simp⟩
    simp only [M, ite_eq_left hm]
    obtain ⟨hne, hE⟩ := he m hm
    have hy : (e m).1 ∈ extras x T m := by rw [hE]; simp
    have hz : (e m).2 ∈ extras x T m := by rw [hE]; simp
    constructor
    · intro p hp
      rw [Finset.mem_singleton] at hp; subst hp
      refine ⟨elig m hm _ hy, elig m hm _ hz, hne, fun h => ?_⟩
      -- otherwise `m`, `y`, `z` would be a base
      have nmy : m ≠ (e m).1 := by
        intro h'; have := (mex.1 hy).1; rw [← h'] at this; exact h0 m (inner_self_eq_zero.1 this)
      have nmz : m ≠ (e m).2 := by
        intro h'; have := (mex.1 hz).1; rw [← h'] at this; exact h0 m (inner_self_eq_zero.1 this)
      have := (hT' {m, (e m).1, (e m).2}).2
        (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨nmy, (mex.1 hy).1⟩, ⟨nmz, (mex.1 hz).1⟩, ⟨hne, h⟩⟩)
      exact (mex.1 hy).2 _ this (by simp) (by simp)
    · intro p hp q hq hpq
      rw [Finset.mem_singleton] at hp hq; exact absurd (hp.trans hq.symm) hpq
  have key := turns_matching hc hx hT M hM
  have k1 : ∑ m, ∑ p ∈ M m, max 0 (1 / 3 - 2 * cosSq x p.1 p.2 - c * (D x T p.1 m + D x T p.2 m)) =
      ∑ m ∈ lowTurns x T, max 0 (1 / 3 - 2 * cosSq x (e m).1 (e m).2 -
        c * (D x T (e m).1 m + D x T (e m).2 m)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (lowTurns x T))]
    · refine Finset.sum_congr rfl fun m hm => ?_
      simp only [M, ite_eq_left hm, Finset.sum_singleton]
    · intro m _ hm; simp only [M, ite_eq_right hm, Finset.sum_empty]
  rw [k1] at key
  have two : ∀ m ∈ lowTurns x T, ∀ f : V → ℝ, ∑ v ∈ extras x T m, f v = f (e m).1 + f (e m).2 := by
    intro m hm f; rw [(he m hm).2, Finset.sum_pair (he m hm).1]
  -- the central terms
  have central : ∀ m ∈ lowTurns x T, m ∉ sameQuarter x T →
      min 1 (2 * cosSq x (e m).1 (e m).2) ≤ ∑ v ∈ extras x T m, D x T m v := by
    intro m hm hS
    rw [two m hm (fun v => D x T m v)]
    obtain ⟨hne, hE⟩ := he m hm
    have hy : (e m).1 ∈ extras x T m := by rw [hE]; simp
    have hz : (e m).2 ∈ extras x T m := by rw [hE]; simp
    obtain ⟨B, h1, h2, -, a, h4, h5, h6⟩ := D_attained hT (elig' m hm _ hy)
    obtain ⟨B', h1', h2', -, a', h4', h5', h6'⟩ := D_attained hT (elig' m hm _ hz)
    obtain rfl : B' = B := (mL.1 hm).1.1.unique ⟨h1', h2'⟩ ⟨h1, h2⟩
    have ym : ⟪x (e m).1, x m⟫_ℝ = 0 := (extra_comm (mex.1 hy)).1
    have zm : ⟪x (e m).2, x m⟫_ℝ = 0 := (extra_comm (mex.1 hz)).1
    rw [h6, h6', mate_irrelevant h0 (hT _ h1) h2 h4' h4 h5' h5 zm]
    obtain ⟨b, hb, hbm, hba⟩ : ∃ b ∈ B', b ≠ m ∧ b ≠ a := by
      have : 0 < ((B'.erase m).erase a).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h5, h4⟩), Finset.card_erase_of_mem h2,
          (hT _ h1).card_eq]; norm_num
      obtain ⟨b, hb⟩ := Finset.card_pos.1 this
      simp only [Finset.mem_erase] at hb
      exact ⟨b, hb.2.2, hb.2.1, hb.1⟩
    have cc := fun {y z : V} (h : ⟪x y, x m⟫_ℝ = 0) =>
      coords (z := z) h0 (hT _ h1) h2 h4 hb h5 hbm hba.symm h
    have hy1 := cc (z := (e m).1) ym
    have hz1 := cc (z := (e m).2) zm
    have hyz := cc (z := (e m).2) ym
    rw [real_inner_self_eq_norm_sq, nx_norm h0, one_pow, ← sq, ← sq] at hy1 hz1
    have hneg : (⟪nx x (e m).1, nx x a⟫_ℝ * ⟪nx x (e m).1, nx x b⟫_ℝ) *
        (⟪nx x (e m).2, nx x a⟫_ℝ * ⟪nx x (e m).2, nx x b⟫_ℝ) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      refine hS (Finset.mem_filter.2 ⟨hm, _, hy, _, hz, hne, B', h1, h2, a, h4, b, hb, h5, hbm, hba.symm, ?_⟩)
      have np := fun v => norm_pos_iff.2 (h0 v)
      have e1 : ∀ u v, ⟪x u, x v⟫_ℝ = ⟪nx x u, nx x v⟫_ℝ * (‖x u‖ * ‖x v‖) := fun u v => by
        rw [nx_inner, div_mul_cancel₀ _ (mul_pos (np u) (np v)).ne']
      rw [e1, e1, e1, e1]
      have hn := mul_pos (mul_pos (mul_pos (np (e m).1) (np a)) (mul_pos (np (e m).1) (np b)))
        (mul_pos (mul_pos (np (e m).2) (np a)) (mul_pos (np (e m).2) (np b)))
      have := mul_pos hpos hn
      refine lt_of_lt_of_eq this (by ring)
    have := quarters hy1 hz1 hneg
    rw [hyz, nx_sq, nx_sq, nx_sq] at this
    exact this
  have each : ∀ m ∈ lowTurns x T, (1 / 3 : ℝ) ≤
      max 0 (1 / 3 - 2 * cosSq x (e m).1 (e m).2 - c * (D x T (e m).1 m + D x T (e m).2 m)) +
      c * ∑ v ∈ extras x T m, D x T v m + ∑ v ∈ extras x T m, D x T m v +
      if m ∈ sameQuarter x T then 1 / 3 else 0 := by
    intro m hm
    have a1 := le_max_left 0
      (1 / 3 - 2 * cosSq x (e m).1 (e m).2 - c * (D x T (e m).1 m + D x T (e m).2 m))
    have a2 := le_max_right 0
      (1 / 3 - 2 * cosSq x (e m).1 (e m).2 - c * (D x T (e m).1 m + D x T (e m).2 m))
    have a3 : 0 ≤ c * ∑ v ∈ extras x T m, D x T v m :=
      mul_nonneg hc0 (Finset.sum_nonneg fun _ _ => D_nonneg _ _)
    have a4 : 0 ≤ ∑ v ∈ extras x T m, D x T m v := Finset.sum_nonneg fun _ _ => D_nonneg _ _
    split_ifs with hS
    · linarith
    · have h2 := central m hm hS
      have h3 := two m hm (fun v => D x T v m)
      rw [← h3] at a1 a2 ⊢
      rcases min_choice 1 (2 * cosSq x (e m).1 (e m).2) with h | h <;> rw [h] at h2 <;> linarith
  have tot := Finset.sum_le_sum each
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at tot
  have fS : (lowTurns x T).filter (· ∈ sameQuarter x T) = sameQuarter x T := by
    rw [Finset.filter_mem_eq_inter]; exact Finset.inter_eq_right.2 (Finset.filter_subset _ _)
  rw [fS] at tot
  have sub : lowTurns x T ⊆ Finset.univ.filter (Low x T) := fun m hm => by simp [(mL.1 hm).1]
  have s1 : ∑ m ∈ lowTurns x T, ∑ v ∈ extras x T m, D x T m v ≤
      ∑ u with Low x T u, ∑ v ∈ extras x T u, D x T u v :=
    Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Finset.sum_nonneg fun _ _ => D_nonneg _ _
  have s2 : ∑ m ∈ lowTurns x T, ∑ v ∈ extras x T m, D x T v m ≤
      ∑ u with Low x T u, ∑ v ∈ extras x T u, D x T u v := by
    rw [Finset.sum_comm' (t' := Finset.univ.filter (Low x T))
      (s' := fun v => (extras x T v).filter (· ∈ lowTurns x T))]
    · exact Finset.sum_le_sum fun v _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ => D_nonneg _ _
    · intro m v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨mex.2 (extra_comm (mex.1 h2)), h1⟩, (mL.1 h1).2.2 v h2⟩
      · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h2, mex.2 (extra_comm (mex.1 h1))⟩
  have s3 := mul_le_mul_of_nonneg_left s2 hc0
  rw [add_mul, one_mul]
  linarith

end Turns
