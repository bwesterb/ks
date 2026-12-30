import TwoStars.Stars
import TwoStars.Numbers

/-!
# Two disjoint stars of three bases: main theorems

`twoStars`: math-model 020.  `savings`: the same total with what the single rays save.
`score_cases` is the finite check of the text (`check.py`), in units of `10⁻⁸`.
-/

open scoped InnerProductSpace

namespace TwoStars

open Classical TriangleRules
open NoFourfold
open PatternRule (dir)

/-! ### The finite check -/

/-- `F(3,d)`, rounded up, in units of `10⁻⁸`. -/
def FN : ℕ → ℕ
  | 0 => 0
  | 1 => 3463949
  | 2 => 5615950
  | 3 => 7048111
  | 4 => 8051188
  | 5 => 8782003
  | _ => 9331433

/-- The allowance of `n` rays in one base with together `d` extra neighbours. -/
def PN (n d : ℕ) : ℕ := min (1555240 * d) (2585680 * n + 262400 * d)

lemma PN_add (n d k : ℕ) : PN n d + 262400 * k ≤ PN n (d + k) := by unfold PN; omega

/-- The total, when no right angle is missing. -/
def top (o α β m t j : ℕ) : ℕ :=
  FN (o + α + m) + FN (o + β + t) + PN 6 (β + j + (15 - 3 * m)) + PN 6 (α + j + (15 - 3 * t)) +
    PN 15 (m + (15 - 3 * m) + t + (15 - 3 * t) + 20)

/-- The three rows, with the room they leave. -/
def Row (m t j N : ℕ) : Prop :=
  (m = 1 ∧ t = 2 ∧ j = 4 ∧ N < 100524800) ∨ (m = 2 ∧ t = 2 ∧ j = 3 ∧ N < 100524800) ∨
    (m = 2 ∧ t = 2 ∧ j = 4 ∧ N < 101049600)

instance (m t j N : ℕ) : Decidable (Row m t j N) := by unfold Row; infer_instance

lemma top_cases : ∀ o α β : Fin 2, ∀ m t j : Fin 6, (α : ℕ) + β ≤ 1 → (j : ℕ) + 2 * α ≤ 6 →
    (j : ℕ) + 2 * β ≤ 6 → ((o : ℕ) = 1 → (α : ℕ) = 0 ∧ (β : ℕ) = 0 ∧ (j : ℕ) = 0) →
    top o α β m t j ≤ 100583021 ∧ (100000000 ≤ top o α β m t j → (o : ℕ) = 0 ∧
      (((α : ℕ) = 1 ∧ (β : ℕ) = 0 ∧ Row m t j (top o α β m t j)) ∨
        ((α : ℕ) = 0 ∧ (β : ℕ) = 1 ∧ Row t m j (top o α β m t j)))) := by
  decide +kernel

attribute [irreducible] FN PN top

/-- **The finite check.**  `p`, `q`: right angles of the leaves with loose bases, `J`: joined pairs. -/
lemma score_cases {o α β m t j p q J : ℕ} (ho : o ≤ 1) (hab : α + β ≤ 1) (h1 : j + 2 * α ≤ 6)
    (h2 : j + 2 * β ≤ 6) (h3 : o = 1 → α = 0 ∧ β = 0 ∧ j = 0) (hj : j ≤ 5) (hm : m ≤ 5) (ht : t ≤ 5)
    (hp : p + 3 * m ≤ 15) (hq : q + 3 * t ≤ 15) (hJ : J ≤ 10) {N : ℕ}
    (hN : N = FN (o + α + m) + FN (o + β + t) + PN 6 (β + j + p) + PN 6 (α + j + q) +
      PN 15 (m + p + t + q + 2 * J)) :
    N ≤ 100583021 ∧ (100000000 ≤ N → o = 0 ∧ ∃ miss, J + p + q + miss = 10 + (15 - 3 * m) + (15 - 3 * t) ∧
      ((α = 1 ∧ β = 0 ∧ ((m = 1 ∧ t = 2 ∧ j = 4 ∧ miss = 0) ∨ (m = 2 ∧ t = 2 ∧ j = 3 ∧ miss = 0) ∨
          (m = 2 ∧ t = 2 ∧ j = 4 ∧ miss ≤ 1))) ∨
       (α = 0 ∧ β = 1 ∧ ((t = 1 ∧ m = 2 ∧ j = 4 ∧ miss = 0) ∨ (t = 2 ∧ m = 2 ∧ j = 3 ∧ miss = 0) ∨
          (t = 2 ∧ m = 2 ∧ j = 4 ∧ miss ≤ 1))))) := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show p ≤ 15 - 3 * m by omega)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show q ≤ 15 - 3 * t by omega)
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hJ
  have T := top_cases ⟨o, by omega⟩ ⟨α, by omega⟩ ⟨β, by omega⟩ ⟨m, by omega⟩ ⟨t, by omega⟩
    ⟨j, by omega⟩ hab h1 h2 h3
  dsimp only at T
  have key : N + 524800 * (a + b + c) ≤ top o α β m t j := by
    have k1 := PN_add 6 (β + j + p) a
    have k2 := PN_add 6 (α + j + q) b
    have k3 := PN_add 15 (m + p + t + q + 2 * J) (a + b + 2 * c)
    unfold top
    rw [show β + j + (15 - 3 * m) = β + j + p + a by omega,
      show α + j + (15 - 3 * t) = α + j + q + b by omega,
      show m + (15 - 3 * m) + t + (15 - 3 * t) + 20 = m + p + t + q + 2 * J + (a + b + 2 * c) by omega,
      hN]
    generalize PN 6 (β + j + p) = x1 at *
    generalize PN 6 (β + j + p + a) = x2 at *
    generalize PN 6 (α + j + q) = x3 at *
    generalize PN 6 (α + j + q + b) = x4 at *
    generalize PN 15 (m + p + t + q + 2 * J) = x5 at *
    generalize PN 15 (m + p + t + q + 2 * J + (a + b + 2 * c)) = x6 at *
    generalize FN (o + α + m) = x7
    generalize FN (o + β + t) = x8
    clear T hN
    omega
  clear hN
  generalize top o α β m t j = M at *
  refine ⟨by omega, fun h => ?_⟩
  obtain ⟨T1, T2⟩ := T.2 (by omega)
  refine ⟨T1, a + b + c, by omega, ?_⟩
  unfold Row at T2
  rcases T2 with ⟨h4, h5, ⟨r1, r2, r3, r4⟩ | ⟨r1, r2, r3, r4⟩ | ⟨r1, r2, r3, r4⟩⟩ |
    ⟨h4, h5, ⟨r1, r2, r3, r4⟩ | ⟨r1, r2, r3, r4⟩ | ⟨r1, r2, r3, r4⟩⟩
  · exact Or.inl ⟨h4, h5, Or.inl ⟨r1, r2, r3, by omega⟩⟩
  · exact Or.inl ⟨h4, h5, Or.inr (Or.inl ⟨r1, r2, r3, by omega⟩)⟩
  · exact Or.inl ⟨h4, h5, Or.inr (Or.inr ⟨r1, r2, r3, by omega⟩)⟩
  · exact Or.inr ⟨h4, h5, Or.inl ⟨r1, r2, r3, by omega⟩⟩
  · exact Or.inr ⟨h4, h5, Or.inr (Or.inl ⟨r1, r2, r3, by omega⟩)⟩
  · exact Or.inr ⟨h4, h5, Or.inr (Or.inr ⟨r1, r2, r3, by omega⟩)⟩

/-! ### The shares of the rays -/

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {v w : V}

omit [Fintype V] in
lemma position (h : IsTwoStars x T v w) : TakeOver.Position (orthGraph x) x :=
  ⟨h.rays.ne_zero, fun _ _ hh => hh.2⟩

/-- The rays that may beat `u` are its extra neighbours. -/
lemma beaters_eq (h : IsTwoStars x T v w) (u : V) :
    beaters (orthGraph x) T u = e (orthGraph x) T {u} (T.biUnion id) := by
  unfold beaters e
  rw [Finset.sum_singleton, ← Finset.card_filter]
  congr 1; ext y
  rw [Finset.mem_filter, Finset.mem_filter, mem_union_iff]
  simp only [Finset.mem_univ, true_and, MayBeat, Extra]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, h1, h3.elim id fun h3 t ht ut yt => ?_⟩
    rcases shared_only h h3.1 with rfl | rfl <;> rcases shared_only h h3.2 with rfl | rfl
    · exact h1.ne rfl
    · exact h.apart t ht ut yt
    · exact h.apart t ht yt ut
    · exact h1.ne rfl
  · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, Or.inl h3⟩

lemma share_centre (h : IsTwoStars x T v w) (h6 : e (orthGraph x) T {v} (T.biUnion id) ≤ 6) :
    dir.real (Event (orthGraph x) T x v) ≤ FN (e (orthGraph x) T {v} (T.biUnion id)) / 10 ^ 8 := by
  obtain ⟨b1, b2, -⟩ := bounds x _ T (position h) h.base v (cov₁ h)
  rw [beaters_eq h, h.three₁] at b1 b2
  generalize e (orthGraph x) T {v} (T.biUnion id) = d at *
  have go : ∀ {r : ℝ}, (∃ w, 0 < w ∧ w < Real.pi / 2 ∧ 3 * lossBase w + d * lossBeater w ≤ r) →
      dir.real (Event (orthGraph x) T x v) ≤ r := by
    rintro r ⟨w, w0, w1, hr⟩
    have := b2 w w0 w1
    push_cast at this; linarith
  interval_cases d
  · refine b1.trans (le_of_eq ?_)
    unfold F FN
    have s0 := Mates.s_zero
    unfold Mates.s at s0
    push_cast at s0 ⊢
    rw [show Real.pi * 3 / (2 * 3 + 0) = Real.pi / (2 * (0 + 1)) by ring]
    linarith
  · exact go (by push_cast [FN]; exact three_1)
  · exact go (by push_cast [FN]; exact three_2)
  · exact go (by push_cast [FN]; exact three_3)
  · exact go (by push_cast [FN]; exact three_4)
  · exact go (by push_cast [FN]; exact three_5)
  · exact go (by push_cast [FN]; exact three_6)

lemma share_private (h : IsTwoStars x T v w) {u : V} (hu : u ∈ T.biUnion id) (uv : u ≠ v) (uw : u ≠ w) :
    dir.real (Event (orthGraph x) T x u) ≤ allow (e (orthGraph x) T {u} (T.biUnion id)) := by
  obtain ⟨-, -, b⟩ := bounds x _ T (position h) h.base u (mem_union_iff.1 hu)
  have := b fun hs => (shared_only h hs).elim uv uw
  rw [beaters_eq h] at this
  exact this.trans (private_bound _)

omit [Fintype V] in
/-- The allowances of a set of rays, in units of `10⁻⁸`. -/
lemma sum_allow {G : SimpleGraph V} (P : Finset V) {n : ℕ} (hn : P.card ≤ n) :
    ∑ u ∈ P, allow (e G T {u} (T.biUnion id)) ≤ PN n (e G T P (T.biUnion id)) / 10 ^ 8 := by
  have hd : (e G T P (T.biUnion id) : ℝ) = ∑ u ∈ P, (e G T {u} (T.biUnion id) : ℝ) := by
    rw [e_sum]; push_cast; rfl
  have hn' : (P.card : ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)]
  unfold PN
  push_cast
  refine le_min ?_ ?_
  · have : ∑ u ∈ P, allow (e G T {u} (T.biUnion id)) ≤ ∑ u ∈ P, 0.0155524 * (e G T {u} (T.biUnion id) : ℝ) :=
      Finset.sum_le_sum fun u _ => min_le_left _ _
    rw [← Finset.mul_sum, ← hd] at this
    linarith
  · have : ∑ u ∈ P, allow (e G T {u} (T.biUnion id)) ≤
        ∑ u ∈ P, (0.0258568 + 0.002624 * (e G T {u} (T.biUnion id) : ℝ)) :=
      Finset.sum_le_sum fun u _ => min_le_right _ _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hd, Finset.sum_const, nsmul_eq_mul] at this
    linarith

/-- **The total.**  All numbers of a pair of stars without colouring, and what single rays save. -/
theorem total (h : IsTwoStars x T v w) (hU : GraphUncolourable (orthGraph x) T) :
    ∃ N : ℕ, N = FN (e (orthGraph x) T {v} {w} + e (orthGraph x) T {v} (leaves T w) + touched x T v w v) +
        FN (e (orthGraph x) T {v} {w} + e (orthGraph x) T {w} (leaves T v) + touched x T v w w) +
        PN 6 (e (orthGraph x) T {w} (leaves T v) + leafPairs x T v w + leafLoose x T v w v) +
        PN 6 (e (orthGraph x) T {v} (leaves T w) + leafPairs x T v w + leafLoose x T v w w) +
        PN 15 (touched x T v w v + leafLoose x T v w v + touched x T v w w + leafLoose x T v w w +
          2 * (joined x T v w).card) ∧
      ∀ S ⊆ T.biUnion id, v ∉ S → w ∉ S →
        1 + ∑ u ∈ S, (allow (e (orthGraph x) T {u} (T.biUnion id)) - dir.real (Event (orthGraph x) T x u))
          ≤ N / 10 ^ 8 := by
  refine ⟨_, rfl, fun S hS vS wS => ?_⟩
  have h' := h.swap
  have d1 := deg_centre h
  have d2 := deg_centre h'
  have d3 := deg_leaves h
  have d4 := deg_leaves h'
  have d5 := deg_loose h
  rw [touched_comm, e_comm {w} {v}] at d2
  rw [leafPairs_comm, leafLoose_comm] at d4
  have t1 := touched_le h
  have t2 := touched_le h'
  rw [touched_comm] at t2
  have o1 : e (orthGraph x) T {v} {w} ≤ 1 := e_le_one fun a ha b hb a' ha' b' hb' _ _ =>
    ⟨(Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 ha').symm,
      (Finset.mem_singleton.1 hb).trans (Finset.mem_singleton.1 hb').symm⟩
  have a1 := one_leaf h' (b := v) (ne h)
  have a2 := one_leaf h (b := w) (ne h).symm
  have six1 : e (orthGraph x) T {v} (T.biUnion id) ≤ 6 := by
    by_contra hc
    obtain ⟨b, hb, hvb⟩ := pos_iff.1 (by omega : 1 ≤ e (orthGraph x) T {v} {w})
    rw [Finset.mem_singleton.1 hb] at hvb
    have := (centres_rule h hvb).1
    omega
  have six2 : e (orthGraph x) T {w} (T.biUnion id) ≤ 6 := by
    by_contra hc
    obtain ⟨b, hb, hvb⟩ := pos_iff.1 (by omega : 1 ≤ e (orthGraph x) T {v} {w})
    rw [Finset.mem_singleton.1 hb] at hvb
    have := (centres_rule h hvb).2.1
    omega
  have c1 := share_centre h six1
  have c2 := share_centre h' six2
  have s1 := sum_allow (G := orthGraph x) (T := T) _ (card_leaves' h)
  have s2 := sum_allow (G := orthGraph x) (T := T) _ (card_leaves' h')
  have s3 := sum_allow (G := orthGraph x) (T := T) _ (card_looseRays h)
  rw [d1] at c1; rw [d2] at c2; rw [d3] at s1; rw [d4] at s2; rw [d5] at s3
  have one := shares_ge_one dir TakeOver.dir_ac (position h) (T := T)
    (fun t ht => ⟨Finset.card_pos.1 (by rw [(h.base t ht).card_eq]; norm_num),
      fun a ha b hb hab => (h.base t ht).isClique ha hb hab⟩) hU
  have eU : Finset.univ.filter (Covered T) = T.biUnion id := by
    ext u; rw [Finset.mem_filter, mem_union_iff]; simp
  rw [eU] at one
  -- the savings of `S` are at most those of all private rays
  set g : V → ℝ := fun u => if u = v ∨ u = w then 0 else
    allow (e (orthGraph x) T {u} (T.biUnion id)) - dir.real (Event (orthGraph x) T x u) with hg
  have g0 : ∀ u ∈ T.biUnion id, 0 ≤ g u := fun u hu => by
    simp only [hg]; split_ifs with hh
    · exact le_rfl
    · push Not at hh; linarith [share_private h hu hh.1 hh.2]
  have gS : ∑ u ∈ S, (allow (e (orthGraph x) T {u} (T.biUnion id)) - dir.real (Event (orthGraph x) T x u))
      ≤ ∑ u ∈ T.biUnion id, g u := by
    refine (Finset.sum_congr rfl fun u hu => ?_).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg hS fun u hu _ => g0 u hu)
    have : ¬(u = v ∨ u = w) := by rintro (rfl | rfl); exacts [vS hu, wS hu]
    simp only [hg, ite_eq_right this]
  have sum := sum_parts h fun u => dir.real (Event (orthGraph x) T x u) + g u
  have gp : ∀ u, u ≠ v → u ≠ w → dir.real (Event (orthGraph x) T x u) + g u =
      allow (e (orthGraph x) T {u} (T.biUnion id)) := fun u h1 h2 => by
    simp only [hg, ite_eq_right (not_or.2 ⟨h1, h2⟩)]; ring
  have dj := Finset.disjoint_iff_ne.1 (star_star_disj h)
  have vm : v ∈ ({v} ∪ leaves T v : Finset V) := by simp
  have wm : w ∈ ({w} ∪ leaves T w : Finset V) := by simp
  have r1 : ∀ u ∈ leaves T v, dir.real (Event (orthGraph x) T x u) + g u =
      allow (e (orthGraph x) T {u} (T.biUnion id)) := fun u hu =>
    gp u (mem_leaves.1 hu).1 (dj u (Finset.mem_union_right _ hu) w wm)
  have r2 : ∀ u ∈ leaves T w, dir.real (Event (orthGraph x) T x u) + g u =
      allow (e (orthGraph x) T {u} (T.biUnion id)) := fun u hu =>
    gp u (dj v vm u (Finset.mem_union_right _ hu)).symm (mem_leaves.1 hu).1
  have r3 : ∀ u ∈ looseRays T v w, dir.real (Event (orthGraph x) T x u) + g u =
      allow (e (orthGraph x) T {u} (T.biUnion id)) := fun u hu =>
    gp u (Finset.disjoint_iff_ne.1 (star_loose h (Or.inl rfl)) v vm u hu).symm
      (Finset.disjoint_iff_ne.1 (star_loose h (Or.inr rfl)) w wm u hu).symm
  have gv : g v = 0 := by simp [hg]
  have gw : g w = 0 := by simp [hg]
  rw [Finset.sum_congr rfl r1, Finset.sum_congr rfl r2, Finset.sum_congr rfl r3,
    Finset.sum_add_distrib, gv, gw] at sum
  push_cast
  linarith

omit [Fintype V] in
/-- The finite check applied to the numbers of the stars. -/
lemma cases (h : IsTwoStars x T v w) {N : ℕ}
    (hN : N = FN (e (orthGraph x) T {v} {w} + e (orthGraph x) T {v} (leaves T w) + touched x T v w v) +
        FN (e (orthGraph x) T {v} {w} + e (orthGraph x) T {w} (leaves T v) + touched x T v w w) +
        PN 6 (e (orthGraph x) T {w} (leaves T v) + leafPairs x T v w + leafLoose x T v w v) +
        PN 6 (e (orthGraph x) T {v} (leaves T w) + leafPairs x T v w + leafLoose x T v w w) +
        PN 15 (touched x T v w v + leafLoose x T v w v + touched x T v w w + leafLoose x T v w w +
          2 * (joined x T v w).card)) :
    N ≤ 100583021 ∧ (100000000 ≤ N → e (orthGraph x) T {v} {w} = 0 ∧ ∃ miss,
      (joined x T v w).card + leafLoose x T v w v + leafLoose x T v w w + miss =
        10 + (15 - 3 * touched x T v w v) + (15 - 3 * touched x T v w w) ∧
      ((e (orthGraph x) T {v} (leaves T w) = 1 ∧ e (orthGraph x) T {w} (leaves T v) = 0 ∧
        ((touched x T v w v = 1 ∧ touched x T v w w = 2 ∧ leafPairs x T v w = 4 ∧ miss = 0) ∨
          (touched x T v w v = 2 ∧ touched x T v w w = 2 ∧ leafPairs x T v w = 3 ∧ miss = 0) ∨
          (touched x T v w v = 2 ∧ touched x T v w w = 2 ∧ leafPairs x T v w = 4 ∧ miss ≤ 1))) ∨
       (e (orthGraph x) T {v} (leaves T w) = 0 ∧ e (orthGraph x) T {w} (leaves T v) = 1 ∧
        ((touched x T v w w = 1 ∧ touched x T v w v = 2 ∧ leafPairs x T v w = 4 ∧ miss = 0) ∨
          (touched x T v w w = 2 ∧ touched x T v w v = 2 ∧ leafPairs x T v w = 3 ∧ miss = 0) ∨
          (touched x T v w w = 2 ∧ touched x T v w v = 2 ∧ leafPairs x T v w = 4 ∧ miss ≤ 1))))) := by
  have h' := h.swap
  have t2 := touched_le h'
  have p2 := leafLoose_le h'
  have l2 := leaf_rule h'
  rw [touched_comm] at t2 p2
  rw [leafLoose_comm] at p2
  rw [leafPairs_comm] at l2
  have o1 : e (orthGraph x) T {v} {w} ≤ 1 := e_le_one fun a ha b hb a' ha' b' hb' _ _ =>
    ⟨(Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 ha').symm,
      (Finset.mem_singleton.1 hb).trans (Finset.mem_singleton.1 hb').symm⟩
  exact score_cases o1 (not_both h) (leaf_rule h) l2 (fun ho => by
    obtain ⟨b, hb, hvb⟩ := pos_iff.1 ho.symm.le
    rw [Finset.mem_singleton.1 hb] at hvb
    exact centres_rule h hvb) (not_six h) (touched_le h) t2 (leafLoose_le h) p2 (joined_le h) hN

/-- **Savings.** -/
theorem savings : Savings := by
  intro V _ x T v w h hU
  refine ⟨fun u hu h1 h2 => share_private h hu h1 h2, fun S hS vS wS => ?_⟩
  obtain ⟨N, hN, H⟩ := total h hU
  have h1 : (N : ℝ) ≤ 100583021 := by exact_mod_cast (cases h hN).1
  have := H S hS vS wS
  linarith

omit [Fintype V] in
lemma orth_iff (h : IsTwoStars x T v w) {a b : V} (ha : a = v ∨ a ∈ leaves T v)
    (hb : b = w ∨ b ∈ leaves T w) : ⟪x a, x b⟫_ℝ = 0 ↔ Extra (orthGraph x) T a b :=
  ⟨extra_of h ha hb, fun h => h.1.2⟩

/-- `Remains` from the numbers. -/
lemma remains (h : IsTwoStars x T v w) {miss : ℕ} (ho : e (orthGraph x) T {v} {w} = 0)
    (ha : e (orthGraph x) T {v} (leaves T w) = 1) (hb : e (orthGraph x) T {w} (leaves T v) = 0)
    (hs : (joined x T v w).card + leafLoose x T v w v + leafLoose x T v w w + miss =
      10 + (15 - 3 * touched x T v w v) + (15 - 3 * touched x T v w w))
    (hr : (touched x T v w v = 1 ∧ touched x T v w w = 2 ∧ leafPairs x T v w = 4 ∧ miss = 0) ∨
      (touched x T v w v = 2 ∧ touched x T v w w = 2 ∧ leafPairs x T v w = 3 ∧ miss = 0) ∨
      (touched x T v w v = 2 ∧ touched x T v w w = 2 ∧ leafPairs x T v w = 4 ∧ miss ≤ 1)) :
    Remains x T v w := by
  have h' := h.swap
  refine ⟨fun h0 => ?_, ?_, fun u hu h0 => ?_, miss, hr, hs, ?_⟩
  · have := pos_iff.2 ⟨w, Finset.mem_singleton_self w, extra_of h (Or.inl rfl) (Or.inl rfl) h0⟩
    omega
  · obtain ⟨u, hu, hvu⟩ := pos_iff.1 ha.symm.le
    refine ⟨u, ⟨hu, hvu.1.2⟩, fun y ⟨hy, h0⟩ => ?_⟩
    unfold e at ha
    rw [Finset.sum_singleton, ← Finset.card_filter] at ha
    exact Finset.card_le_one.1 ha.le y (Finset.mem_filter.2 ⟨hy, extra_of h (Or.inl rfl) (Or.inr hy) h0⟩)
      u (Finset.mem_filter.2 ⟨hu, hvu⟩)
  · have := pos_iff.2 ⟨u, hu, extra_of h' (Or.inl rfl) (Or.inr hu) h0⟩
    omega
  · have E2 := two_numExtra (x := x) (T := T)
    have ep := sum_parts h fun u => e (orthGraph x) T {u} (T.biUnion id)
    rw [← e_sum, ← e_sum, ← e_sum, ← e_sum] at ep
    have d1 := deg_centre h
    have d2 := deg_centre h'
    have d3 := deg_leaves h
    have d4 := deg_leaves h'
    have d5 := deg_loose h
    rw [touched_comm, e_comm {w} {v}] at d2
    rw [leafPairs_comm, leafLoose_comm] at d4
    omega

/-- **Theorem (math-model 020).** -/
theorem twoStars : TwoStarsTheorem := by
  intro V _ x T v w h hU
  obtain ⟨N, hN, H⟩ := total h hU
  have h1 := H ∅ (Finset.empty_subset _) (Finset.notMem_empty v) (Finset.notMem_empty w)
  rw [Finset.sum_empty, add_zero, le_div_iff₀ (by positivity)] at h1
  have h2 : 100000000 ≤ N := by exact_mod_cast (by linarith : (100000000 : ℝ) ≤ N)
  obtain ⟨ho, miss, hs, hr⟩ := (cases h hN).2 h2
  rcases hr with ⟨ha, hb, hr⟩ | ⟨ha, hb, hr⟩
  · exact Or.inl (remains h ho ha hb hs hr)
  · right
    refine remains h.swap (miss := miss) (by rw [e_comm]; exact ho) hb ha ?_ ?_ <;>
      rw [touched_comm (v := v) (w := w) v, touched_comm (v := v) (w := w) w]
    · rw [joined_comm, leafLoose_comm (v := v) (w := w) v, leafLoose_comm (v := v) (w := w) w]; omega
    · rw [leafPairs_comm]; exact hr

/-- **At least 36 extra pairs, and nine of the ten pairs of loose bases joined.** -/
theorem corollary : Corollary := by
  intro V _ x T v w h hU
  have key : ∀ {v w}, IsTwoStars x T v w → Remains x T v w →
      36 ≤ numExtra x T ∧ 9 ≤ (joined x T v w).card := by
    intro v w h r
    obtain ⟨miss, h1, h2, h3⟩ := r.row
    have p1 := leafLoose_le h
    have p2 := leafLoose_le h.swap
    rw [touched_comm, leafLoose_comm] at p2
    omega
  rcases twoStars x T v w h hU with r | r
  · exact key h r
  · have := key h.swap r
    rwa [joined_comm] at this

end TwoStars
