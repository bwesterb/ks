import JoinedStars.Rows

/-!
# Two joined stars of three bases are impossible (math-model 023b)

`low_save`: a private pair of leaves of small height saves three times `L`.  `master`: the sum of the shares in
numbers.  `finish`: the elimination and the end.
-/

open scoped InnerProductSpace

namespace JoinedStars

open Classical TriangleRules
open NoFourfold StarBases

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

namespace Conf
variable {v w y : V} {l l' m m' : Fin 3 → V} (h : Conf x T v w y l l' m m')
include h

omit h [Fintype V] in
lemma leaf_star {i : Fin 3} {a : V} (ha : a = l i ∨ a = l' i) : a ∈ starRays v w l l' m m' := by
  unfold starRays
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  rcases ha with rfl | rfl
  · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
  · exact Or.inl (Or.inr ⟨i, rfl⟩)

omit [Fintype V] in
lemma leaf_ne {i : Fin 3} (hi : i ≠ 0) {a : V} (ha : a = l i ∨ a = l' i) : a ≠ v ∧ a ≠ w := by
  constructor
  · rcases ha with rfl | rfl
    exacts [(h.sv.ne i).symm, (h.sv.ne' i).symm]
  · rintro rfl
    refine hi (h.sv.inj i 0 (two_common h.ns h.base (h.sv.mem i) (h.sv.mem 0) h.vw (by simp)
      (by rcases ha with k | k <;> simp [← k]) (by simp) (by simp [h.l0])))

omit [Fintype V] in
lemma leaf_cov {i : Fin 3} {a : V} (ha : a = l i ∨ a = l' i) : Covered T a :=
  ⟨_, h.sv.mem i, by rcases ha with rfl | rfl <;> simp⟩

omit [Fintype V] in
/-- The two leaves of a pair, each with exactly two extra neighbours. -/
lemma pair_save {i : Fin 3} (hi : i ≠ 0) {κ s : ℝ} (hs : Save κ s) (s0 : 0 ≤ s) (s1 : s ≤ 0.0064)
    (h3 : 3 ≤ ((loose T v w).filter (SatB x T l l')).card)
    (hk : ∀ o ∈ loose T v w, SatB x T l l' o → ∀ n, Num x T l l' o n → hgt x v n i ≤ κ)
    (d1 : ed x T (l i) (T.biUnion id) = 2) (d2 : ed x T (l' i) (T.biUnion id) = 2) :
    sh1 x T (l i) + sh1 x T (l' i) + 3 * s ≤ 4 * 0.0155524 := by
  have : Nonempty V := ⟨v⟩
  have k1 := h.leaf_save (h.sv.mem i) (h.sv.ne i) (h.sv.ne' i) (h.sv.mates i) (h.leaf_ne hi (Or.inl rfl)).2
    (by rw [nbr_card]; exact d1) hs s0 s1
  have k2 := h.leaf_save (a := l' i) (b := l i) (by
      rw [show ({v, l' i, l i} : Finset V) = {v, l i, l' i} by ext; simp; tauto]; exact h.sv.mem i)
    (h.sv.ne' i) (h.sv.ne i) (h.sv.mates i).symm (h.leaf_ne hi (Or.inr rfl)).2
    (by rw [nbr_card]; exact d2) hs s0 s1
  have H : ∀ o ∈ (loose T v w).filter (SatB x T l l'), ∃ n, Num x T l l' o n := fun o ho =>
    h.num (Finset.mem_filter.1 ho).1 (Finset.mem_filter.1 ho).2
  choose! n hn using H
  set g : V → Prop := fun u => ⟪un (x v), un (x u)⟫_ℝ ^ 2 ≤ κ
  have c : ((loose T v w).filter (SatB x T l l')).card ≤
      ((nbr x T (l i)).filter g ∪ (nbr x T (l' i)).filter g).card := by
    refine Finset.card_le_card_of_injOn (fun o => n o i) (fun o ho => ?_) fun o ho o' ho' hoo => ?_
    · have hh := hn o ho
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ho
      have cu : Covered T (n o i) := ⟨o, (mem_loose.1 h1).1, hh.mem i⟩
      have gg : g (n o i) := hk o h1 h2 _ hh
      refine Finset.mem_coe.2 (Finset.mem_union.2 ?_)
      rcases hh.ext i with k | k
      · exact Or.inl (Finset.mem_filter.2 ⟨mem_nbr.2 ⟨cu, k.symm⟩, gg⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨mem_nbr.2 ⟨cu, k.symm⟩, gg⟩)
    · by_contra hne
      have hoo : n o i = n o' i := hoo
      exact Finset.disjoint_left.1 (h.loose_ne (Finset.mem_filter.1 ho).1 (Finset.mem_filter.1 ho').1 hne)
        ((hn o ho).mem i) (hoo ▸ (hn o' ho').mem i)
  have c' : (3:ℝ) ≤ ((nbr x T (l i)).filter g).card + ((nbr x T (l' i)).filter g).card := by
    exact_mod_cast h3.trans (c.trans (Finset.card_union_le _ _))
  have := mul_le_mul_of_nonneg_left c' s0
  linarith

/-- **The saving at the private leaves of `v`**: three saturating bases, a private pair of leaves whose rays
have squared height at most `κ`, and at most eight extra pairs. -/
theorem low_save {κ s : ℝ} (hs : Save κ s) (s0 : 0 ≤ s) (s1 : 3 * s ≤ 0.0129284)
    (h3 : 3 ≤ (sat x T (loose T v w) l l' y).card + (sat x T (loose T v w) l l' w).card)
    (hk : ∃ i, i ≠ 0 ∧ ∃ o ∈ loose T v w, SatB x T l l' o ∧ ∃ p, Num x T l l' o p ∧ hgt x v p i ≤ κ)
    (d8 : dl x T (loose T v w) l l' ≤ 8) :
    sh1 x T (l 1) + sh1 x T (l' 1) + (sh1 x T (l 2) + sh1 x T (l' 2)) ≤ 8 * 0.0155524 - 3 * s := by
  obtain ⟨i, hi, o, ho, so, p, hp, low⟩ := hk
  have hk' : ∀ o ∈ loose T v w, SatB x T l l' o → ∀ n, Num x T l l' o n → hgt x v n i ≤ κ :=
    fun o' ho' so' n hn => by rw [h.hgt_eq ho ho' so so' hp hn i]; exact low
  have h3' : 3 ≤ ((loose T v w).filter (SatB x T l l')).card := by
    rw [← Finset.card_union_of_disjoint h.sat_disj] at h3
    refine h3.trans (Finset.card_le_card fun o ho => ?_)
    rcases Finset.mem_union.1 ho with k | k
    · exact Finset.mem_filter.2 ⟨(mem_sat.1 k).1, (mem_sat.1 k).2.1⟩
    · exact Finset.mem_filter.2 ⟨(mem_sat.1 k).1, (mem_sat.1 k).2.1⟩
  have n1 : (1 : Fin 3) ≠ 0 := by decide
  have n2 : (2 : Fin 3) ≠ 0 := by decide
  have q : ∀ {j : Fin 3} {a : V}, j ≠ 0 → (a = l j ∨ a = l' j) →
      sh1 x T a ≤ 0.0155524 * (ed x T a (T.biUnion id) : ℝ) ∧
      sh1 x T a ≤ 0.0258568 + 0.002624 * (ed x T a (T.biUnion id) : ℝ) := fun hj ha =>
    h.private_le (h.leaf_cov ha) (h.leaf_ne hj ha).1 (h.leaf_ne hj ha).2
  have a1 := q n1 (Or.inl rfl); have a2 := q n1 (Or.inr rfl)
  have a3 := q n2 (Or.inl rfl); have a4 := q n2 (Or.inr rfl)
  have b1 := h.deg_star (leaf_star (i := 1) (Or.inl rfl))
  have b2 := h.deg_star (leaf_star (i := 1) (Or.inr rfl))
  have b3 := h.deg_star (leaf_star (i := 2) (Or.inl rfl))
  have b4 := h.deg_star (leaf_star (i := 2) (Or.inr rfl))
  unfold dl ex at d8
  have sum : ed x T (l 1) (T.biUnion id) + ed x T (l' 1) (T.biUnion id) +
      (ed x T (l 2) (T.biUnion id) + ed x T (l' 2) (T.biUnion id)) ≤ 8 := by omega
  by_cases all : ed x T (l 1) (T.biUnion id) = 2 ∧ ed x T (l' 1) (T.biUnion id) = 2 ∧
      ed x T (l 2) (T.biUnion id) = 2 ∧ ed x T (l' 2) (T.biUnion id) = 2
  · obtain ⟨e1, e2, e3, e4⟩ := all
    have hi' : i = 1 ∨ i = 2 := (by decide : ∀ c : Fin 3, c ≠ 0 → c = 1 ∨ c = 2) i hi
    rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4
    push_cast at a1 a2 a3 a4
    rcases hi' with rfl | rfl
    · have := h.pair_save n1 hs s0 (by linarith) h3' hk' e1 e2
      linarith [a3.1, a4.1]
    · have := h.pair_save n2 hs s0 (by linarith) h3' hk' e3 e4
      linarith [a1.1, a2.1]
  · generalize ed x T (l 1) (T.biUnion id) = p1 at *
    generalize ed x T (l' 1) (T.biUnion id) = p2 at *
    generalize ed x T (l 2) (T.biUnion id) = p3 at *
    generalize ed x T (l' 2) (T.biUnion id) = p4 at *
    have sumR : (p1:ℝ) + p2 + (p3 + p4) ≤ 8 := by exact_mod_cast sum
    have cases5 : p1 + p2 + (p3 + p4) ≤ 7 ∨ 3 ≤ p1 ∨ 3 ≤ p2 ∨ 3 ≤ p3 ∨ 3 ≤ p4 := by omega
    rcases cases5 with k | k | k | k | k
    · have k : (p1:ℝ) + p2 + (p3 + p4) ≤ 7 := by exact_mod_cast k
      linarith [a1.1, a2.1, a3.1, a4.1]
    · have k : (3:ℝ) ≤ p1 := by exact_mod_cast k
      linarith [a1.2, a2.1, a3.1, a4.1]
    · have k : (3:ℝ) ≤ p2 := by exact_mod_cast k
      linarith [a1.1, a2.2, a3.1, a4.1]
    · have k : (3:ℝ) ≤ p3 := by exact_mod_cast k
      linarith [a1.1, a2.1, a3.2, a4.1]
    · have k : (3:ℝ) ≤ p4 := by exact_mod_cast k
      linarith [a1.1, a2.1, a3.1, a4.2]

/-! ### The total in numbers -/

/-- A centre stays within `C(d)`. -/
lemma centre_le : sh1 x T v ≤ (Cn (ex x T (loose T v w) v) : ℝ) / 10 ^ 8 := by
  have hd : ed x T v (T.biUnion id) ≤ ex x T (loose T v w) v := h.deg_star (by unfold starRays; simp)
  have hdR : (ed x T v (T.biUnion id) : ℝ) ≤ ex x T (loose T v w) v := by exact_mod_cast hd
  have c := h.centre_single
  generalize ex x T (loose T v w) v = d at *
  match d with
  | 0 =>
    have hdR : (ed x T v (T.biUnion id) : ℝ) ≤ 0 := by exact_mod_cast hd
    simp only [Cn]; norm_num at c ⊢; linarith
  | 1 =>
    have hdR : (ed x T v (T.biUnion id) : ℝ) ≤ 1 := by exact_mod_cast hd
    simp only [Cn]; norm_num at c ⊢; linarith
  | 2 => simp only [Cn]; exact h.centre_joint (k := 3) (by omega) (by simpa using TwoStars.three_3)
  | 3 => simp only [Cn]; exact h.centre_joint (k := 4) (by omega) (by simpa using TwoStars.three_4)
  | 4 => simp only [Cn]; exact h.centre_joint (k := 5) (by omega) (by simpa using TwoStars.three_5)
  | 5 => simp only [Cn]; exact h.centre_joint (k := 6) (by omega) (by simpa using TwoStars.three_6)
  | k + 6 => simp only [Cn]; push_cast at hdR ⊢; norm_num at hdR ⊢; linarith

omit h [Fintype V] in
lemma pn_of {n d : ℕ} {r : ℝ} (h1 : r ≤ 0.0155524 * d) (h2 : r ≤ 0.0258568 * n + 0.002624 * d) :
    r ≤ (Pn n d : ℝ) / 10 ^ 8 := by
  unfold Pn
  rw [Nat.cast_min, le_div_iff₀ (by norm_num)]
  refine le_min ?_ ?_ <;> push_cast <;> linarith

lemma y_le : sh1 x T y ≤ (Pn 1 (ex x T (loose T v w) y) : ℝ) / 10 ^ 8 := by
  have hy : y = l 0 ∨ y = l' 0 := Or.inr h.l0'.symm
  have a := h.private_le (h.leaf_cov hy) h.vy.symm h.wy.symm
  have d : (ed x T y (T.biUnion id) : ℝ) ≤ ex x T (loose T v w) y := by exact_mod_cast h.deg_star (leaf_star hy)
  exact pn_of (by linarith [a.1]) (by push_cast; linarith [a.2])

lemma leaves_le : sh1 x T (l 1) + sh1 x T (l' 1) + (sh1 x T (l 2) + sh1 x T (l' 2)) ≤
    (Pn 4 (dl x T (loose T v w) l l') : ℝ) / 10 ^ 8 := by
  have n1 : (1 : Fin 3) ≠ 0 := by decide
  have n2 : (2 : Fin 3) ≠ 0 := by decide
  have q : ∀ {j : Fin 3} {a : V}, j ≠ 0 → (a = l j ∨ a = l' j) →
      sh1 x T a ≤ 0.0155524 * (ex x T (loose T v w) a : ℝ) ∧
      sh1 x T a ≤ 0.0258568 + 0.002624 * (ex x T (loose T v w) a : ℝ) := fun {j a} hj ha => by
    have b := h.private_le (h.leaf_cov ha) (h.leaf_ne hj ha).1 (h.leaf_ne hj ha).2
    have d : (ed x T a (T.biUnion id) : ℝ) ≤ ex x T (loose T v w) a := by exact_mod_cast h.deg_star (leaf_star ha)
    constructor <;> linarith [b.1, b.2]
  have a1 := q n1 (Or.inl rfl); have a2 := q n1 (Or.inr rfl)
  have a3 := q n2 (Or.inl rfl); have a4 := q n2 (Or.inr rfl)
  refine pn_of ?_ ?_ <;> unfold dl <;> push_cast
  · linarith [a1.1, a2.1, a3.1, a4.1]
  · linarith [a1.2, a2.2, a3.2, a4.2]

/-- The rays of the loose bases. -/
lemma loose_le : ∑ o ∈ loose T v w, ∑ u ∈ o, sh1 x T u ≤ ((18 * 2585680 + 262400 *
    (ex x T (loose T v w) v + ex x T (loose T v w) w + ex x T (loose T v w) y + dl x T (loose T v w) l l' +
      dl x T (loose T v w) m m' + JJ x T (loose T v w)) : ℕ) : ℝ) / 10 ^ 8 := by
  have deg : ∑ o ∈ loose T v w, ∑ u ∈ o, ed x T u (T.biUnion id) ≤
      ex x T (loose T v w) v + ex x T (loose T v w) w + ex x T (loose T v w) y + dl x T (loose T v w) l l' +
      dl x T (loose T v w) m m' + JJ x T (loose T v w) := by
    unfold ex JJ
    rw [dl_eq, dl_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [← e_eq_sum]
    refine (e_mono_right h.cover).trans ((e_union_right _ _ _).trans (add_le_add ?_ (e_biUnion_right _ _)))
    rw [e_eq_sum, sum_ed_comm]
    exact sum_star (g := fun u => ed x T u o) (fun _ => Nat.zero_le _) h.l0 h.l0' h.m0 h.m0'
  have degR : ∑ o ∈ loose T v w, ∑ u ∈ o, (ed x T u (T.biUnion id) : ℝ) ≤
      ((ex x T (loose T v w) v + ex x T (loose T v w) w + ex x T (loose T v w) y + dl x T (loose T v w) l l' +
      dl x T (loose T v w) m m' + JJ x T (loose T v w) : ℕ) : ℝ) := by exact_mod_cast deg
  have one : ∀ o ∈ loose T v w, ∑ u ∈ o, sh1 x T u ≤
      3 * 0.0258568 + 0.002624 * ∑ u ∈ o, (ed x T u (T.biUnion id) : ℝ) := by
    intro o ho
    obtain ⟨hoT, vo, wo⟩ := mem_loose.1 ho
    refine (Finset.sum_le_sum fun u hu => (h.private_le ⟨o, hoT, hu⟩ (fun k => vo (k ▸ hu))
      (fun k => wo (k ▸ hu))).2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, (h.base o hoT).card_eq, ← Finset.mul_sum]
    norm_num
  have s := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_const, h.six, ← Finset.mul_sum] at s
  rw [le_div_iff₀ (by norm_num), Nat.cast_add, Nat.cast_mul 262400]
  norm_num at s ⊢
  push_cast at degR
  linarith

/-- **The charge in whole numbers**: if there is no colouring, `10^8 ≤ tot`. -/
theorem master (hG : GraphUncolourable (orthGraph x) T) {L : ℕ}
    (hL : sh1 x T (m 1) + sh1 x T (m' 1) + (sh1 x T (m 2) + sh1 x T (m' 2)) ≤ (L : ℝ) / 10 ^ 8) :
    10 ^ 8 ≤ tot (ex x T (loose T v w) v) (ex x T (loose T v w) w) (ex x T (loose T v w) y)
      (dl x T (loose T v w) l l') (dl x T (loose T v w) m m') (JJ x T (loose T v w)) L := by
  have t := h.total hG
  have a1 := h.centre_le
  have a2 := h.swap.centre_le
  rw [loose_comm] at a2
  have a3 := h.y_le
  have a4 := h.leaves_le
  have a5 := h.loose_le
  unfold tot
  have : ((10 ^ 8 : ℕ) : ℝ) ≤ ((Cn (ex x T (loose T v w) v) + Cn (ex x T (loose T v w) w) +
      Pn 1 (ex x T (loose T v w) y) + Pn 4 (dl x T (loose T v w) l l') + L + (18 * 2585680 + 262400 *
      (ex x T (loose T v w) v + ex x T (loose T v w) w + ex x T (loose T v w) y + dl x T (loose T v w) l l' +
      dl x T (loose T v w) m m' + JJ x T (loose T v w))) : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add]
    generalize ((18 * 2585680 + 262400 * _ : ℕ) : ℝ) = z at *
    push_cast
    linarith
  exact_mod_cast this
end Conf

/-- **The table of the text**: the rows `(m, t, u)`, `m ≤ t`, with `Q ≥ 1` when no pair is missing, and `10^8 Q`. -/
theorem table : (((Finset.range 7 ×ˢ Finset.range 7 ×ˢ Finset.range 7).filter fun q =>
      q.1 ≤ q.2.1 ∧ q.1 + q.2.1 + q.2.2 ≤ 6 ∧ 10 ^ 8 ≤
        tot q.1 q.2.1 q.2.2 (12 - 2 * q.1) (12 - 2 * q.2.1) 30 (Pn 4 (12 - 2 * q.2.1))).image fun q =>
      (q, tot q.1 q.2.1 q.2.2 (12 - 2 * q.1) (12 - 2 * q.2.1) 30 (Pn 4 (12 - 2 * q.2.1)))) =
    {((0, 2, 4), 100202842), ((1, 1, 2), 100070460), ((1, 1, 3), 100595260), ((1, 1, 4), 101120060),
      ((1, 2, 2), 101174021), ((1, 2, 3), 101698821), ((2, 2, 1), 100459942), ((2, 2, 2), 102277582)} := by
  decide +kernel

/-- **The elimination**, pure arithmetic.  `m, t, u, d, d', J`: the numbers of extra pairs; `a, b` (`a', b'`): the
numbers of bases that saturate `v` (`w`) and meet `y`, or the other centre; `c`: those that meet `y` and
saturate both.  Of all possible numbers with `10^8 ≤ tot` these five rows are left (`30 - J` is twice the `e` of
the text, `12 - 2m - d` its `a`, `12 - 2t - d'` its `b`). -/
theorem rows {m t u d d' J a b a' b' c : ℕ} (mt : m < t ∨ m = t ∧ d ≤ d')
    (c1 : m + (t + u) ≤ 6) (c2 : d + 2 * m ≤ 12) (c2' : d' + 2 * t ≤ 12) (c3 : u + d + 2 * m ≤ 12 + a)
    (c3' : u + d' + 2 * t ≤ 12 + a') (c4 : u + t + d + 2 * m ≤ 12 + (a + b))
    (c4' : u + m + d' + 2 * t ≤ 12 + (a' + b')) (c5 : u + (d + 2 * m) + (d' + 2 * t) ≤ 24 + c)
    (a2 : a ≤ 2) (a2' : a' ≤ 2) (J30 : J ≤ 30)
    (cs : 2 ≤ c → 1 ≤ b' → J + (4 * min b b' + 2) ≤ 30) (q : 10 ^ 8 ≤ tot m t u d d' J (Pn 4 d')) :
    t = 2 ∧ d' = 8 ∧ ((m = 1 ∧ u = 2 ∧ d = 9 ∧ 28 ≤ J) ∨ (m = 1 ∧ u = 2 ∧ d = 8 ∧ J = 30) ∨
      (m = 2 ∧ u = 1 ∧ d = 8 ∧ 29 ≤ J) ∨ (m = 2 ∧ u = 2 ∧ d = 7 ∧ 29 ≤ J)) := by
  have m6 : m ≤ 3 := by omega
  have t6 : t ≤ 6 := by omega
  have u6 : u ≤ 6 := by omega
  have p1 : Pn 1 u ≤ 1555240 * u := min_le_left _ _
  have p2 : Pn 1 u ≤ 2585680 * 1 + 262400 * u := min_le_right _ _
  have p3 : Pn 4 d ≤ 1555240 * d := min_le_left _ _
  have p4 : Pn 4 d ≤ 2585680 * 4 + 262400 * d := min_le_right _ _
  have p5 : Pn 4 d' ≤ 1555240 * d' := min_le_left _ _
  have p6 : Pn 4 d' ≤ 2585680 * 4 + 262400 * d' := min_le_right _ _
  have cs' : c ≤ 1 ∨ b' = 0 ∨ J ≤ 28 - 4 * min b b' := by omega
  clear cs
  unfold tot at q
  generalize Pn 1 u = P1 at *
  generalize Pn 4 d = P2 at *
  generalize Pn 4 d' = P3 at *
  interval_cases m <;> interval_cases t <;> first
    | (exfalso; omega)
    | (simp only [Cn] at q; interval_cases u <;> omega)

/-- The five rows with the angular loss `k₁`, `k₂`. -/
theorem elimination {m t u d d' J a b a' b' c : ℕ} (mt : m < t ∨ m = t ∧ d ≤ d')
    (c1 : m + (t + u) ≤ 6) (c2 : d + 2 * m ≤ 12) (c2' : d' + 2 * t ≤ 12) (c3 : u + d + 2 * m ≤ 12 + a)
    (c3' : u + d' + 2 * t ≤ 12 + a') (c4 : u + t + d + 2 * m ≤ 12 + (a + b))
    (c4' : u + m + d' + 2 * t ≤ 12 + (a' + b')) (c5 : u + (d + 2 * m) + (d' + 2 * t) ≤ 24 + c)
    (a2 : a ≤ 2) (a2' : a' ≤ 2) (J30 : J ≤ 30)
    (cs : 2 ≤ c → 1 ≤ b' → J + (4 * min b b' + 2) ≤ 30) (q : 10 ^ 8 ≤ tot m t u d d' J (Pn 4 d'))
    (k₁ : 29 ≤ J → 1 ≤ c → 3 ≤ a + b → 3 ≤ a' + b' → d' ≤ 8 →
      10 ^ 8 ≤ tot m t u d d' J (8 * 1555240 - 3 * 320000))
    (k₂ : 28 ≤ J → u ≤ 2 → 2 ≤ a' → 1 ≤ b' → (J ≤ 28 → 3 ≤ a + b) → 3 ≤ a' + b' → d' ≤ 8 →
      10 ^ 8 ≤ tot m t u d d' J (8 * 1555240 - 3 * 60000)) : False := by
  obtain ⟨rfl, rfl, r⟩ := rows mt c1 c2 c2' c3 c3' c4 c4' c5 a2 a2' J30 cs q
  rcases r with ⟨rfl, rfl, rfl, r⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, r⟩ | ⟨rfl, rfl, rfl, r⟩
  · rcases Nat.lt_or_ge J 29 with j | j
    · have := k₂ r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      norm_num [tot, Cn, Pn] at this; omega
    · have := k₁ j (by omega) (by omega) (by omega) (by omega)
      norm_num [tot, Cn, Pn] at this; omega
  · have := k₂ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    norm_num [tot, Cn, Pn] at this
  · have := k₁ r (by omega) (by omega) (by omega) (by omega)
    norm_num [tot, Cn, Pn] at this; omega
  · have := k₁ r (by omega) (by omega) (by omega) (by omega)
    norm_num [tot, Cn, Pn] at this; omega

/-- **The configuration has a colouring.** -/
theorem finish {v w y : V} {l l' m m' : Fin 3 → V} (h : Conf x T v w y l l' m m')
    (hG : GraphUncolourable (orthGraph x) T)
    (mt : ex x T (loose T v w) v < ex x T (loose T v w) w ∨ ex x T (loose T v w) v = ex x T (loose T v w) w ∧
      dl x T (loose T v w) l l' ≤ dl x T (loose T v w) m m') : False := by
  have e := loose_comm (T := T) v w
  have s2 := h.swap.count2; have s3 := h.swap.count3; have s4 := h.swap.count4; have sl := h.swap.leaves_le
  have t2 := h.swap.sat_two (Or.inr rfl)
  rw [e] at s2 s3 s4 sl t2
  have J30 := h.missing (S := ∅) (by simp) (by simp)
  rw [Finset.card_empty] at J30
  refine elimination mt h.count1 h.count2 s2 h.count3 s3 h.count4 s4 h.count5 (h.sat_two (Or.inr rfl)) t2
    J30 h.common_sat (h.master hG sl) ?_ ?_
  · intro j1 j2 j3 j4 j5
    have low := h.low_sixth j1 j2 j3 j4
    have k := h.swap.low_save save_sixth (by norm_num) (by norm_num) (by rw [e]; exact j4) (by rw [e]; exact low)
      (by rw [e]; exact j5)
    exact h.master hG (k.trans (by norm_num))
  · intro j1 j2 j3 j4 j5 j6 j7
    have low := h.low_third j1 j2 j3 j4 j5
    have k := h.swap.low_save save_third (by norm_num) (by norm_num) (by rw [e]; exact j6) (by rw [e]; exact low)
      (by rw [e]; exact j7)
    exact h.master hG (k.trans (by norm_num))

/-- **Theorem (math-model 023b).** -/
theorem joinedStars : JoinedStarsTheorem := by
  intro V _ x T v w hx hT h11 h29 vw h3 h3' ⟨t, ht, vt, wt⟩ hG
  obtain ⟨y, -, -, e⟩ := TakeOver.third (hT t ht) vt wt vw
  subst e
  obtain ⟨l, l', m, m', h⟩ := conf_of (x := x) (y := y) ⟨hx, hT, h11, h29, h3, h3', vw, ht⟩
  rcases lt_trichotomy (ex x T (loose T v w) v) (ex x T (loose T v w) w) with k | k | k
  · exact finish h hG (Or.inl k)
  · rcases le_total (dl x T (loose T v w) l l') (dl x T (loose T v w) m m') with k' | k'
    · exact finish h hG (Or.inr ⟨k, k'⟩)
    · exact finish h.swap hG (by rw [loose_comm]; exact Or.inr ⟨k.symm, k'⟩)
  · exact finish h.swap hG (by rw [loose_comm]; exact Or.inl k)

end JoinedStars
