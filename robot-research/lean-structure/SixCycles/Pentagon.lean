import SixCycles.Degrees

/-!
# 14 bases, 30 rays (046c, sections 3 and 4)
-/

open scoped InnerProductSpace

namespace SixCycles

set_option linter.unusedSectionVars false

open Classical TriangleRules SharedOnce SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget
open ReflectedRepairs (OfType priv ex)

/-- **Five vertices and five edges**, no triangle and no four-cycle: a pentagon.  Two vertices that are not joined have a path of length three. -/
theorem pentagon {W : Type} [DecidableEq W] {H : SimpleGraph W} {S : Finset W} (th : Thin H S) (c5 : S.card = 5) (s10 : ∑ a ∈ S, (nb H S a).card = 10)
    {c c' : W} (hc : c ∈ S) (hc' : c' ∈ S) (cc : c ≠ c') (na : ¬H.Adj c c') :
    ∃ p ∈ S, ∃ q ∈ S, H.Adj c p ∧ H.Adj p q ∧ H.Adj q c' ∧ p ≠ c' ∧ q ≠ c ∧ p ≠ q := by
  have bl : ∀ a ∈ S, 1 + ∑ b ∈ nb H S a, (nb H S b).card ≤ 5 := fun a ha => c5 ▸ ball th subset_rfl (fun b _ => Finset.filter_subset _ _) ha
  -- all degrees are two
  have sq : ∑ a ∈ S, (nb H S a).card * (nb H S a).card ≤ 20 := by
    rw [← sum_nb]
    have := Finset.sum_le_card_nsmul S (fun a => ∑ b ∈ nb H S a, (nb H S b).card) 4 fun a ha => by have := bl a ha; omega
    rwa [c5] at this
  have deg : ∀ a ∈ S, (nb H S a).card = 2 := by
    have z : ∑ a ∈ S, (((nb H S a).card : ℤ) - 2) ^ 2 ≤ 0 := by
      have e : ∑ a ∈ S, (((nb H S a).card : ℤ) - 2) ^ 2 = ∑ a ∈ S, (((nb H S a).card : ℤ) * (nb H S a).card) - 4 * ∑ a ∈ S, ((nb H S a).card : ℤ) + 4 * S.card := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.card_eq_sum_ones]; push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have s1 : ∑ a ∈ S, (((nb H S a).card : ℤ) * (nb H S a).card) ≤ 20 := by exact_mod_cast sq
      have s2 : ∑ a ∈ S, ((nb H S a).card : ℤ) = 10 := by exact_mod_cast s10
      rw [e, s2, c5]; push_cast; linarith
    intro a ha
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (((nb H S a).card : ℤ) - 2)).1 (le_antisymm z (Finset.sum_nonneg fun _ _ => sq_nonneg _)) a ha
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    omega
  obtain ⟨m₁, m₂, m12, em⟩ := Finset.card_eq_two.1 (deg c hc)
  have m1 : m₁ ∈ S ∧ H.Adj c m₁ := mem_nb.1 (by rw [em]; simp)
  have m2 : m₂ ∈ S ∧ H.Adj c m₂ := mem_nb.1 (by rw [em]; simp)
  -- the second neighbours
  have nxt : ∀ m, m ∈ S → H.Adj c m → ∃ q ∈ S, H.Adj m q ∧ q ≠ c := fun m hm a => by
    obtain ⟨q, hq, n⟩ := Finset.exists_mem_ne (show 1 < (nb H S m).card by rw [deg m hm]; norm_num) c
    exact ⟨q, (mem_nb.1 hq).1, (mem_nb.1 hq).2, n⟩
  obtain ⟨q₁, q1, a1, n1⟩ := nxt m₁ m1.1 m1.2
  obtain ⟨q₂, q2, a2, n2⟩ := nxt m₂ m2.1 m2.2
  have q12 : q₁ ≠ q₂ := fun h => th.four c hc m₁ m1.1 q₁ q1 m₂ m2.1 n1.symm m12 m1.2 a1 (h ▸ a2.symm) m2.2.symm
  have o1 : q₁ ≠ m₂ := fun h => th.three c hc m₁ m1.1 m₂ m2.1 m1.2 (h ▸ a1) m2.2.symm
  have o2 : q₂ ≠ m₁ := fun h => th.three c hc m₂ m2.1 m₁ m1.1 m2.2 (h ▸ a2) m1.2.symm
  have all : ({c, m₁, m₂, q₁, q₂} : Finset W) = S := by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      exacts [hc, m1.1, m2.1, q1, q2]
    · rw [c5, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨m1.2.ne, m2.2.ne, n1.symm, n2.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨m12, a1.ne, o2.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨o1.symm, a2.ne⟩),
        Finset.card_pair q12]
  have mem : ∀ w ∈ S, w = c ∨ w = m₁ ∨ w = m₂ ∨ w = q₁ ∨ w = q₂ := fun w hw => by rw [← all] at hw; simpa using hw
  -- the two ends are joined
  have qq : H.Adj q₁ q₂ := by
    obtain ⟨r, hr, n⟩ := Finset.exists_mem_ne (show 1 < (nb H S q₁).card by rw [deg _ q1]; norm_num) m₁
    obtain ⟨hr, a⟩ := mem_nb.1 hr
    rcases mem r hr with rfl | rfl | rfl | rfl | rfl
    · exact (th.three r hc m₁ m1.1 q₁ q1 m1.2 a1 a).elim
    · exact absurd rfl n
    · exact (th.four c hc m₁ m1.1 q₁ q1 r hr n1.symm n.symm m1.2 a1 a m2.2.symm).elim
    · exact absurd rfl a.ne
    · exact a
  rcases mem c' hc' with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl cc
  · exact absurd m1.2 na
  · exact absurd m2.2 na
  · exact ⟨m₂, m2.1, q₂, q2, m2.2, a2, qq.symm, o1.symm, n2, a2.ne⟩
  · exact ⟨m₁, m1.1, q₁, q1, m1.2, a1, qq, o2.symm, n1, a1.ne⟩

variable {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}

/-- A ring of six bases gives a `Ring6`. -/
lemma ring_of {B : ZMod 6 → Finset V} (hB : ∀ i, B i ∈ T) (inj : Function.Injective B) (adj : ∀ i, (GB V).Adj (B i) (B (i + 1))) :
    ∃ r, Ring6 T B r := by
  choose h r h1 h2 using fun i => gb_adj.1 (adj i)
  exact ⟨r, hB, inj, h1, h2⟩

/-- The inequalities `0 ≤ X`, `0 ≤ Y` in whole numbers, with the numbers of bases. -/
lemma caps (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (unc : GraphUncolourable G T) (hp : ∀ v ∈ priv T, 1 ≤ ex G T v)
    {p b c : ℕ} (ep : (priv T).card = p) (eb : (lv T 2).card = b) (ec : (lv T 3).card = c) :
    (0 ≤ 453048 * (numExtra G T : ℤ) - 142000 * p - 71000 * numEnds G T + 311048 * (b + 3 * c) + 79420 * room T - 10 ^ 7) ∧
    (0 ≤ 9686500 * (numExtra G T : ℤ) - 2414000 * p + 1373314 * numEnds G T + 17 * (311048 * (b + 3 * c) + 79420 * room T) + 16 * 122963 * (b + 3 * c) +
      25 * 46429 * (OddCycles.oddRings T).card - 25 * 10 ^ 7) := by
  obtain ⟨-, k2, -⟩ := counts hT hF
  obtain ⟨a, b', hab⟩ := types hF
  have R := six_cycle_rule x G T hx hT hF unc hp a b' hab (ι := Empty) (fun k => k.elim) (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
    (fun k => k.elim) (fun k => k.elim) (fun v => by simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty]; positivity)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add] at R
  have n0 : (0 : ℝ) ≤ 79420 * ((Finset.univ.filter fun v => OfType T v 1 1 ∧ ex G T v ≠ 1).card : ℝ) := by positivity
  have X := n0.trans R.1
  have Y := (mul_nonneg (by norm_num) n0).trans R.2
  unfold capX at X; unfold capY at Y
  rw [ep, k2, eb, ec] at X Y
  push_cast at X Y
  constructor
  · exact_mod_cast X
  · exact_mod_cast Y

/-- What `counts` and the impossible subgraphs give, for the arithmetic. -/
lemma limits (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) :
    2 * numShared T = (lv T 1).card + 2 * (lv T 2).card + 3 * (lv T 3).card ∧ room T ≤ (lv T 1).card + (lv T 2).card ∧
    room T + 6 * (lv T 3).card ≤ 2 * numShared T + 2 * (inner T (lv T 3)).card ∧
    2 * room T + 6 * (lv T 3).card ≤ 2 * numShared T + 2 * (inner T (lv T 3)).card + (lv T 1).card ∧
    numShared T ≤ (inner T (lv T 2 ∪ lv T 3)).card + (lv T 1).card ∧ ((lv T 3).card ≤ 9 → (inner T (lv T 3)).card ≤ cap (lv T 3).card) ∧
    ((lv T 2).card + (lv T 3).card ≤ 9 → (inner T (lv T 2 ∪ lv T 3)).card ≤ cap ((lv T 2).card + (lv T 3).card)) := by
  obtain ⟨-, -, k3, k4, k5, k6⟩ := counts hT hF
  have cu : (lv T 2 ∪ lv T 3).card = (lv T 2).card + (lv T 3).card := Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun A h1 h2 => by
    have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega)
  have c23 := cap_inner hx hT hF (S := lv T 2 ∪ lv T 3) (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [cu] at c23
  exact ⟨k3, k4, (room_more hx hT hF).1, k5, k6, cap_inner hx hT hF (Finset.filter_subset _ _), c23⟩

lemma mem_lv {A : Finset V} {k : ℕ} : A ∈ lv T k ↔ A ∈ T ∧ dg T A = k := Finset.mem_filter

/-- Another centre and another base at a base with two centres. -/
lemma other_base {A : Finset V} (dA : dg T A = 2) {v : V} : ∃ B ∈ T, ∃ w, B ≠ A ∧ w ≠ v ∧ Shared T w ∧ w ∈ A ∧ w ∈ B := by
  obtain ⟨w, hw, n⟩ := Finset.exists_mem_ne (show 1 < (sharedIn T A).card by unfold dg at dA; omega) v
  obtain ⟨wA, sw⟩ := mem_sharedIn.1 hw
  obtain ⟨B, hB, BA⟩ := Finset.exists_mem_ne (show 1 < (through T w).card by have := shared_iff.1 sw; omega) A
  exact ⟨B, (mem_through.1 hB).1, w, BA, n, sw, wA, (mem_through.1 hB).2⟩

/-- **30 rays**: at least 16 extra pairs. -/
theorem thirty (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (unc : GraphUncolourable G T) (hp : ∀ v ∈ priv T, 1 ≤ ex G T v)
    (h14 : T.card = 14) (h30 : (T.biUnion id).card = 30) : 16 ≤ numExtra G T := by
  by_contra h16
  have hr := FlatBudget.rays_of hx
  have hT' : ∀ t ∈ T, (orthGraph x).IsNClique 3 t := basesOf hx hT
  obtain ⟨n1, n2⟩ := cover_count hT hF
  have w12 : numShared T = 12 := by omega
  have p18 : (priv T).card = 18 := by omega
  obtain ⟨X, Y⟩ := caps hx hT hF unc hp p18 rfl rfl
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := limits hr hT' hF
  have o4 := four_rings hr hT' hF h14 (Or.inl w12)
  rw [w12] at l1 l3 l4 l5
  obtain ⟨a1, b4, c5, L2, M3, M4⟩ := arith30 (a := (lv T 1).card) (b := (lv T 2).card) (c := (lv T 3).card) (e₃ := (inner T (lv T 3)).card)
    (i := (inner T (lv T 2 ∪ lv T 3)).card) (L := room T) (M := numEnds G T) (o := (OddCycles.oddRings T).card) (B := numExtra G T)
    (by omega) X Y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun h => by rw [Int.toNat_natCast]; exact_mod_cast l6 (by omega))
    (fun h => by rw [← Nat.cast_add, Int.toNat_natCast]; exact_mod_cast l7 (by omega)) (by omega)
  have a1 : (lv T 1).card = 1 := by exact_mod_cast a1
  have b4 : (lv T 2).card = 4 := by exact_mod_cast b4
  have c5 : (lv T 3).card = 5 := by exact_mod_cast c5
  have L2 : room T = 2 := by exact_mod_cast L2
  have l6 := l6 (by omega)
  rw [c5] at l6 l4
  have e5 : (inner T (lv T 3)).card = 5 := by have : cap 5 = 5 := rfl; omega
  have c10 : (NN T).card = 10 := by rw [card_NN hT']; omega
  have cn := fun {v : V} (h : Shared T v) => centre hT hF h
  obtain ⟨ℓ, hℓ⟩ := Finset.card_eq_one.1 a1
  have ℓT : ℓ ∈ T ∧ dg T ℓ = 1 := mem_lv.1 (by rw [hℓ]; simp)
  have uℓ : ∀ A ∈ T, dg T A = 1 → A = ℓ := fun A h1 h2 => by have := mem_lv.2 ⟨h1, h2⟩; rw [hℓ] at this; simpa using this
  have sub2 : ∀ {A B : Finset V}, A ∈ T → B ∈ T → dg T A ≠ 0 → dg T B ≠ 0 → ({A, B} : Finset (Finset V)) ⊆ NN T := fun h1 h2 h3 h4 C hC => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    exacts [mem_NN.2 ⟨h1, h3⟩, mem_NN.2 ⟨h2, h4⟩]
  -- the base with one centre is joined to a base with three
  have leaf : ∀ A ∈ T, dg T A = 2 → ∀ v ∈ A, v ∉ ℓ := fun A hA dA v vA vℓ => by
    have ne : A ≠ ℓ := fun h => by rw [h] at dA; omega
    have w := without_two hr hT' hF hA ℓT.1 ne vA vℓ
    have co := card_out (sub2 hA ℓT.1 (by omega) (by omega))
    rw [Finset.card_pair ne] at co
    exact no_eight hr hT' hF (Finset.sdiff_subset.trans NN_sub) (by omega) (by omega : (inner T (NN T \ {A, ℓ})).card = 10)
  -- the two centres of type `1 1`
  have t11 : ∀ v, Shared T v → most T v ≠ 2 → OfType T v 1 1 ∧ most T v = 1 := fun v sv h => by
    obtain ⟨s, t, sT, tT, st, e, vs, vt, h1, h2, h3, ty, m⟩ := cn sv
    rcases Nat.lt_or_ge (dg T t) 2 with g | g
    · have tl := uℓ t tT (by omega)
      subst tl
      by_cases g2 : dg T s = 2
      · exact absurd vt (leaf s sT g2 v vs)
      · exact absurd (uℓ s sT (by omega)) st
    · have e1 : dg T s = 2 := by omega
      have e2 : dg T t = 2 := by omega
      rw [e1, e2] at ty; rw [e1] at m; exact ⟨ty, m⟩
  have two : (Finset.univ.filter fun v => OfType T v 1 1).card ≥ 2 := by
    have : room T ≤ ∑ v with Shared T v, if OfType T v 1 1 then 1 else 0 := Finset.sum_le_sum fun v hv => by
      have sv := (Finset.mem_filter.1 hv).2
      by_cases h : most T v = 2
      · rw [h]; exact Nat.zero_le _
      · obtain ⟨h1, h2⟩ := t11 v sv h; rw [ite_eq_left h1, h2]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, L2] at this
    exact this.trans (Finset.card_le_card fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩)
  obtain ⟨a, b, hab⟩ := types hF
  have X95 : capX G T ≤ 95472 := by
    obtain ⟨-, k2, -⟩ := counts hT hF
    unfold capX; rw [k2, b4, c5, L2, p18]
    have g1 : (numExtra G T : ℝ) ≤ 15 := by exact_mod_cast (by omega : numExtra G T ≤ 15)
    have g2 : (3 : ℝ) ≤ numEnds G T := by exact_mod_cast M3
    push_cast; linarith
  -- one of them has one extra pair
  have ⟨v, tv, ev⟩ : ∃ v, OfType T v 1 1 ∧ ex G T v = 1 := by
    by_contra hc
    push Not at hc
    have R := (six_cycle_rule x G T hx hT hF unc hp a b hab (ι := Empty) (fun k => k.elim) (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
      (fun k => k.elim) (fun k => k.elim) (fun v => by simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty]; positivity)).1
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add] at R
    rw [show (Finset.univ.filter fun v => OfType T v 1 1 ∧ ex G T v ≠ 1) = Finset.univ.filter fun v => OfType T v 1 1 from
      Finset.filter_congr fun v _ => ⟨fun h => h.1, fun h => ⟨h, hc v h⟩⟩] at R
    have : (2 : ℝ) ≤ ((Finset.univ.filter fun v => OfType T v 1 1).card : ℝ) := by exact_mod_cast two
    linarith
  have sv : Shared T v := by obtain ⟨s, t, st, e, -⟩ := tv; exact shared_iff.2 (by rw [e, Finset.card_pair st])
  obtain ⟨d, d', dT, dT', dd, e, vd, vd', h1, h2, h3, ty, m⟩ := cn sv
  have mv : most T v = 1 := most_eq tv le_rfl
  have g1 : dg T d = 2 := by omega
  have g2 : dg T d' = 2 := by
    by_contra h
    exact leaf d dT g1 v vd (uℓ d' dT' (by omega) ▸ vd')
  -- the other bases at `d` and `d'` have three centres
  have cub : ∀ d d', d ∈ T → d' ∈ T → d ≠ d' → v ∈ d → v ∈ d' → dg T d = 2 → dg T d' = 2 → ∃ c ∈ lv T 3, (GB V).Adj d c := by
    intro d d' dT dT' dd vd vd' g1 g2
    obtain ⟨c, cT, w, cd, wv, sw, wd, wc⟩ := other_base g1 (v := v)
    refine ⟨c, mem_lv.2 ⟨cT, ?_⟩, gb_adj.2 ⟨cd.symm, w, wd, wc⟩⟩
    by_contra n3
    have c3 : dg T c ≤ 3 := card_sharedIn_le hT cT
    have c0 : dg T c ≠ 0 := (mem_NN.1 (through_NN sw (mem_through.2 ⟨cT, wc⟩))).2
    have c1 : dg T c ≠ 1 := fun h => leaf d dT g1 w wd (uℓ c cT h ▸ wc)
    have c2 : dg T c = 2 := by omega
    have cd' : c ≠ d' := fun h => dd (OddCycles.share_two hr hT' dT dT' wv wd vd (h ▸ wc) vd')
    have lne : ∀ {A}, dg T A = 2 → A ≠ ℓ := fun h h' => by rw [h'] at h; omega
    set R : Finset (Finset V) := {d, d', c, ℓ} with hR
    have cR : R.card = 4 := by
      rw [hR, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨dd, cd.symm, lne g1⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨cd'.symm, lne g2⟩), Finset.card_pair (lne c2)]
    have RN : R ⊆ NN T := fun A hA => by
      simp only [hR, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl
      · exact mem_NN.2 ⟨dT, by omega⟩
      · exact mem_NN.2 ⟨dT', by omega⟩
      · exact mem_NN.2 ⟨cT, by omega⟩
      · exact mem_NN.2 ⟨ℓT.1, by omega⟩
    have co := card_out RN
    have i := inner_out (T := T) R
    have le : (Finset.univ.filter fun v => Shared T v ∧ ∃ A ∈ R, A ∈ T ∧ v ∈ A).card ≤ 5 := by
      have s : (Finset.univ.filter fun v => Shared T v ∧ ∃ A ∈ R, A ∈ T ∧ v ∈ A) ⊆
          sharedIn T d ∪ ((sharedIn T d').erase v ∪ ((sharedIn T c).erase w ∪ sharedIn T ℓ)) := fun u hu => by
        obtain ⟨-, su, A, hA, -, uA⟩ := Finset.mem_filter.1 hu
        simp only [Finset.mem_union, Finset.mem_erase, mem_sharedIn]
        simp only [hR, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨uA, su⟩
        · by_cases h : u = v
          · subst h; exact Or.inl ⟨vd, su⟩
          · exact Or.inr (Or.inl ⟨h, uA, su⟩)
        · by_cases h : u = w
          · subst h; exact Or.inl ⟨wd, su⟩
          · exact Or.inr (Or.inr (Or.inl ⟨h, uA, su⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨uA, su⟩))
      refine (Finset.card_le_card s).trans ((Finset.card_union_le _ _).trans ?_)
      have a1 := Finset.card_union_le ((sharedIn T d').erase v) ((sharedIn T c).erase w ∪ sharedIn T ℓ)
      have a2 := Finset.card_union_le ((sharedIn T c).erase w) (sharedIn T ℓ)
      rw [Finset.card_erase_of_mem (mem_sharedIn.2 ⟨vd', sv⟩)] at a1
      rw [Finset.card_erase_of_mem (mem_sharedIn.2 ⟨wc, sw⟩)] at a2
      have l := ℓT.2
      unfold dg at g1 g2 c2 l
      omega
    have six' : (NN T \ R).card = 6 := by omega
    have := cap_inner hr hT' hF (S := NN T \ R) (Finset.sdiff_subset.trans NN_sub) (by omega)
    rw [six', show cap 6 = 6 from rfl] at this
    omega
  obtain ⟨c, hc, adc⟩ := cub d d' dT dT' dd vd vd' g1 g2
  obtain ⟨c', hc', adc'⟩ := cub d' d dT' dT dd.symm vd' vd g2 g1
  have th := thinT hr hT' hF
  have add : (GB V).Adj d d' := gb_adj.2 ⟨dd, v, vd, vd'⟩
  have cT := (mem_lv.1 hc).1
  have cT' := (mem_lv.1 hc').1
  have s3 : lv T 3 ⊆ T := Finset.filter_subset _ _
  have not3 : ∀ {A B : Finset V}, dg T A = 2 → B ∈ lv T 3 → A ≠ B := fun h h' e => by rw [e, (mem_lv.1 h').2] at h; omega
  have cc : c ≠ c' := fun h => th.three d dT d' dT' c cT add (h ▸ adc') adc.symm
  have na : ¬(GB V).Adj c c' := fun h => th.four d dT d' dT' c' cT' c cT (not3 g1 hc') (not3 g2 hc) add adc' h.symm adc.symm
  obtain ⟨p, hp3, q, hq3, k1, k2, k3, k4, k5, k6⟩ := pentagon (Thin.sub th s3) c5 (by rw [handshake hr hT' hF s3, e5]) hc hc' cc na
  -- the ring
  let B : ZMod 6 → Finset V := (([c, d, d', c', q, p] : List (Finset V)).get : Fin 6 → Finset V)
  have BT : ∀ i, B i ∈ T := by
    intro i; change Fin 6 at i
    fin_cases i
    exacts [cT, dT, dT', cT', s3 hq3, s3 hp3]
  have nd : ([c, d, d', c', q, p] : List (Finset V)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨(not3 g1 hc).symm, (not3 g2 hc).symm, cc, k5.symm, k1.ne⟩, ⟨dd, not3 g1 hc', not3 g1 hq3, not3 g1 hp3⟩,
      ⟨not3 g2 hc', not3 g2 hq3, not3 g2 hp3⟩, ⟨k3.ne.symm, k4.symm⟩, k6.symm⟩
  have Bi : Function.Injective B := List.nodup_iff_injective_get.1 nd
  have Ba : ∀ i, (GB V).Adj (B i) (B (i + 1)) := by
    intro i; change Fin 6 at i
    fin_cases i
    exacts [adc.symm, add, adc', k3.symm, k2.symm, k1.symm]
  obtain ⟨r, hR⟩ := ring_of BT Bi Ba
  -- its centres
  have tyr : ∀ i, r i = v ∨ a (r i) = 2 := by
    intro i
    have si := hR.shared hF i
    by_cases h : most T (r i) = 2
    · exact Or.inr ((most_eq (hab _ si).1 (hab _ si).2).symm.trans h)
    left
    obtain ⟨-, m1⟩ := t11 _ si h
    have no3 : ∀ A ∈ lv T 3, r i ∉ A := fun A hA hi => by
      have : (sharedIn T A).card - 1 ≤ most T (r i) := Finset.le_sup (f := fun t => (sharedIn T t).card - 1) (mem_through.2 ⟨(mem_lv.1 hA).1, hi⟩)
      have := (mem_lv.1 hA).2; unfold dg at this; omega
    have l := hR.left i
    have r' := hR.right i
    change Fin 6 at i
    fin_cases i
    · exact absurd l (no3 _ hc)
    · by_contra n; exact dd (OddCycles.share_two hr hT' dT dT' n l vd r' vd')
    · exact absurd r' (no3 _ hc')
    · exact absurd l (no3 _ hc')
    · exact absurd l (no3 _ hq3)
    · exact absurd l (no3 _ hp3)
  have av : a v = 1 ∧ b v = 1 := by
    obtain ⟨h1, h2⟩ := hab v sv
    exact ReflectedRepairs.type_eq h1 h2 tv le_rfl
  have F := (six_cycle_rule x G T hx hT hF unc hp a b hab (ι := Unit) (fun _ => 2) (fun _ => B) (fun _ => r) (fun _ => by norm_num) (fun _ => hR)
    (fun _ i => by
      rcases tyr i with h | h
      · rw [h]; exact Or.inr ⟨av.1, av.2, ev.le⟩
      · exact Or.inl h)
    (fun u => by
      by_cases h : u ∈ Set.range r
      · obtain ⟨i, rfl⟩ := h
        rw [Finset.sum_filter]
        simp only [Set.mem_range_self, ite_true, Finset.univ_unique, Finset.sum_singleton]
        rcases tyr i with h | h
        · rw [h, av.1, av.2]; norm_num
        · rw [h]; have : (0 : ℝ) ≤ b (r i) := Nat.cast_nonneg _
          push_cast; linarith
      · rw [Finset.sum_filter]; simp only [h, ite_false, Finset.sum_const_zero]; positivity)).1
  simp only [Finset.univ_unique, Finset.sum_singleton] at F
  have : (0 : ℝ) ≤ ((Finset.univ.filter fun v => OfType T v 1 1 ∧ ex G T v ≠ 1).card : ℝ) := Nat.cast_nonneg _
  linarith

end SixCycles
