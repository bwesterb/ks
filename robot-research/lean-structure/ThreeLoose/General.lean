import ThreeLoose.Main

/-! # General forms -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace ThreeLoose

/-! ### 1. Loose bases -/

/-- **Averages.**  Any finite number of loose bases with special rays, any weights on colourings of
the core: the chances `P(u = 1)`, each times the number of right angles of `u` to loose rays, add up
to at least 3. -/
theorem weighted_blocked {V : Type} [Fintype V] {x : V → E} (h : IsKS x) {J : Type} [Fintype J]
    {L : J → Fin 3 → V} (hL : ∀ j, IsLoose x (L j)) (hA : ∀ j k, j ≠ k → Apart (L j) (L k))
    (hg : ∀ j, ∃ g, ∀ k b, j ≠ k → ¬Orth x (L j g) (L k b))
    {C : Type} [Fintype C] {c : C → Set V} (hc : ∀ i, IsColouring x (core L) (c i))
    {w : C → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    3 ≤ ∑ u ∈ Finset.univ.filter (fun u => u ∈ core L), (∑ i, if u ∈ c i then w i else 0) *
      ((Finset.univ.filter fun p : J × Fin 3 => Orth x u (L p.1 p.2)).card : ℝ) := by
  set q : V → ℝ := fun u => ((Finset.univ.filter fun p : J × Fin 3 => Orth x u (L p.1 p.2)).card : ℝ)
    with hq
  set D := Finset.univ.filter (fun u => u ∈ core L) with hD
  -- one colouring
  have one : ∀ i, (3 : ℝ) ≤ ∑ u ∈ D, if u ∈ c i then q u else 0 := by
    intro i
    have h1 := three_blocked h hL hA hg (hc i)
    have h2 : ∑ j, (blocked x (c i) (L j)).card ≤
        ∑ u ∈ D.filter (fun u => u ∈ c i),
          (Finset.univ.filter fun p : J × Fin 3 => Orth x u (L p.1 p.2)).card := by
      rw [← Finset.card_sigma]
      refine le_trans ?_ Finset.card_biUnion_le
      refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2)) ?_ ?_
      · rintro ⟨j, a⟩ hp
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, blocked, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp
        obtain ⟨v, hv, o⟩ := hp
        refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨v, ?_, ?_⟩)
        · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (hc i).subset hv⟩, hv⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, o⟩
      · rintro ⟨j, a⟩ _ ⟨j', a'⟩ _ e
        simpa using e
    rw [← Finset.sum_filter, hq]
    simp only
    exact_mod_cast h1.trans h2
  calc (3 : ℝ) = ∑ i, w i * 3 := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i, w i * ∑ u ∈ D, (if u ∈ c i then q u else 0) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (one i) (hw i)
    _ = ∑ u ∈ D, (∑ i, if u ∈ c i then w i else 0) * q u := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp

/-- **Nine right angles.**  If the core has a balanced average (every ray is 1 with chance at most
1/3), at least 9 right angles join it to the loose bases. -/
theorem nine_of_balanced {V : Type} [Fintype V] {x : V → E} (h : IsKS x) {J : Type} [Fintype J]
    {L : J → Fin 3 → V} (hL : ∀ j, IsLoose x (L j)) (hA : ∀ j k, j ≠ k → Apart (L j) (L k))
    (hg : ∀ j, ∃ g, ∀ k b, j ≠ k → ¬Orth x (L j g) (L k b))
    {C : Type} [Fintype C] {c : C → Set V} (hc : ∀ i, IsColouring x (core L) (c i))
    {w : C → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hb : ∀ u ∈ core L, ∑ i, (if u ∈ c i then w i else 0) ≤ 1 / 3) :
    9 ≤ ∑ u ∈ Finset.univ.filter (fun u => u ∈ core L),
      (Finset.univ.filter fun p : J × Fin 3 => Orth x u (L p.1 p.2)).card := by
  have h1 := weighted_blocked h hL hA hg hc hw hw1
  have h2 := h1.trans (Finset.sum_le_sum fun u hu =>
    mul_le_mul_of_nonneg_right (hb u (Finset.mem_filter.1 hu).2) (Nat.cast_nonneg _))
  rw [← Finset.mul_sum] at h2
  have h3 : (9 : ℝ) ≤ ∑ u ∈ Finset.univ.filter (fun u => u ∈ core L),
      ((Finset.univ.filter fun p : J × Fin 3 => Orth x u (L p.1 p.2)).card : ℝ) := by linarith
  exact_mod_cast h3

/-! ### 2. The count with shared rays -/

/-- `s` rays in one base, `m` rays in several bases that have an extra pair:
`3 E ≥ 2 s + m - T + 1`. -/
theorem extra_count_shared {V : Type} [Fintype V] {G : SimpleGraph V} (h : Critical G) :
    2 * (Finset.univ.filter fun v => Loose G v).card +
      (Finset.univ.filter fun v => ¬Loose G v ∧ ∃ y, Partner G v y).card + 1 ≤
      3 * numExtra G + (G.cliqueFinset 3).card := by
  have h1 := low_count h
  have h2 := (extraGraph G).sum_degrees_eq_twice_card_edges
  have h4 : ∀ v ∈ (Finset.univ : Finset V), (if Loose G v then 2 else 0) +
      (if ¬Loose G v ∧ ∃ y, Partner G v y then 1 else 0) ≤
      (extraGraph G).degree v + if Low G v then 1 else 0 := by
    intro v _
    by_cases hv : Loose G v
    · have h5 := Loose.degree hv
      have h6 := h.three_le_degree v
      simp only [hv, not_true_eq_false, false_and, ite_true, ite_false]
      split_ifs with hl
      · omega
      · have : G.degree v ≠ 3 := fun e => hl ⟨hv, e⟩
        omega
    · have hl : ¬Low G v := fun hl => hv hl.loose
      simp only [hv, hl, not_false_eq_true, true_and, ite_false]
      split_ifs with hy
      · obtain ⟨y, hy⟩ := hy
        have : 0 < (extraGraph G).degree v :=
          ((extraGraph G).degree_pos_iff_exists_adj v).2 ⟨y, hy⟩
        omega
      · omega
  have h5 := Finset.sum_le_sum h4
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.card_filter,
    ← Finset.card_filter, Finset.sum_const, smul_eq_mul, h2] at h5
  unfold numExtra numLow at *
  omega

/-- **Lower bound for loose bases and bow-ties**: `T = l + 2 b` bases, `l` loose, `b` bow-ties, and
`3 E ≥ 5 l + 7 b + 1`. -/
theorem extra_ge_pieces {V : Type} [Fintype V] {x : V → E} (h : IsSmallestKS x) {l b : ℕ}
    (hl : (Exchange.loose ((orthGraph x).cliqueFinset 3)).card = l)
    (hT : ((orthGraph x).cliqueFinset 3).card = l + 2 * b) (hn : Fintype.card V = 3 * l + 5 * b) :
    5 * l + 7 * b + 1 ≤ 3 * numExtra (orthGraph x) := by
  have cl : ∀ {t}, t ∈ (orthGraph x).cliqueFinset 3 ↔ (orthGraph x).IsNClique 3 t :=
    SimpleGraph.mem_cliqueFinset_iff
  have hc := h.critical
  obtain ⟨two, one, tot⟩ := count_tight (T := (orthGraph x).cliqueFinset 3)
    (fun t ht => (cl.1 ht).card_eq) (fun v => by
      obtain ⟨a, b, qa, qb, ab⟩ := hc.in_triangle v
      exact ⟨{v, a, b}, tri_of_adj qa qb ab, by simp⟩) (by omega)
  have hsh : ∀ v, v ∈ shared ((orthGraph x).cliqueFinset 3) ↔ ¬Loose (orthGraph x) v := by
    intro v
    obtain ⟨a, b, qa, qb, ab⟩ := hc.in_triangle v
    constructor
    · intro hv hlo
      obtain ⟨t, ht, s, hs, hts⟩ := Finset.one_lt_card.1 (Finset.mem_filter.1 hv).2
      obtain ⟨t0, -, hu⟩ := hlo
      exact hts ((hu t (Finset.mem_filter.1 ht)).trans (hu s (Finset.mem_filter.1 hs)).symm)
    · intro hlo
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt
      refine hlo ⟨{v, a, b}, ⟨tri_of_adj qa qb ab, by simp⟩, fun t ht => ?_⟩
      have h7 : (thr ((orthGraph x).cliqueFinset 3) v).card ≤ 1 := by omega
      exact Finset.card_le_one.1 h7 t (Finset.mem_filter.2 ht) _
        (Finset.mem_filter.2 ⟨tri_of_adj qa qb ab, by simp⟩)
  -- every shared ray has an extra pair
  have hp : ∀ v, ¬Loose (orthGraph x) v → ∃ y, Partner (orthGraph x) v y := by
    intro v hv
    have hvS := (hsh v).2 hv
    obtain ⟨_, rfl, hy⟩ := hc.chosen (R := {v}) ⟨v, rfl⟩
      (by rintro t - a - b - rfl rfl; rfl) (by
        rintro t s ht hs ⟨w, hvt, hw⟩ ⟨z, hzt, hzs⟩
        rw [Set.mem_singleton_iff.1 hw] at hvt
        by_contra hno
        have hvs : v ∉ s := fun e => hno ⟨v, e, rfl⟩
        have hts : t ≠ s := by rintro rfl; exact hvs hvt
        have tl : t ∉ Exchange.loose ((orthGraph x).cliqueFinset 3) := fun hh =>
          Finset.disjoint_left.1 ((mem_loose.1 hh).2 s (cl.2 hs) hts.symm) hzs hzt
        have hz : z ∈ shared ((orthGraph x).cliqueFinset 3) := Finset.mem_filter.2
          ⟨Finset.mem_univ _, Finset.one_lt_card.2 ⟨t, Finset.mem_filter.2 ⟨cl.2 ht, hzt⟩, s,
            Finset.mem_filter.2 ⟨cl.2 hs, hzs⟩, hts⟩⟩
        exact hvs (one t (cl.2 ht) tl z hzt v hvt hz hvS ▸ hzs))
    exact hy
  have h1 := extra_count_shared hc
  have h2 : (Finset.univ.filter fun v => ¬Loose (orthGraph x) v ∧ ∃ y, Partner (orthGraph x) v y) =
      shared ((orthGraph x).cliqueFinset 3) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hv => (hsh v).2 hv.1, fun hv => ⟨(hsh v).1 hv, hp v ((hsh v).1 hv)⟩⟩
  have h3 : (Finset.univ.filter fun v => Loose (orthGraph x) v).card +
      (shared ((orthGraph x).cliqueFinset 3)).card = Fintype.card V := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (fun v => Loose (orthGraph x) v)
    rw [← Finset.card_univ, ← this]
    congr 2
    ext v
    simp [hsh]
  rw [h2] at h1
  omega

/-- 29 rays, 11 bases, three loose: 15, one better than `fourteen`, from the centres. -/
theorem between_15_and_43 {V : Type} [Fintype V] {x : V → E} (h : IsSmallestKS x)
    (hn : Fintype.card V = 29) (hT : ((orthGraph x).cliqueFinset 3).card = 11)
    (hl : (Exchange.loose ((orthGraph x).cliqueFinset 3)).card = 3) :
    15 ≤ numExtra (orthGraph x) ∧ numExtra (orthGraph x) ≤ 43 := by
  refine ⟨?_, (between_14_and_43 h hn hT hl).2⟩
  have := extra_ge_pieces h (b := 4) hl (by omega) (by omega)
  omega

/-- **Upper bound**: `t` loose bases, each with a ray that has no right angle to another loose base,
and `b` bow-ties: `E ≤ 3 b(b-1)/2 + 2 t b + t(t-1)/2 - 2`. -/
theorem extra_le_pieces {V : Type} [Fintype V] {x : V → E} (h : IsKS x) {t b : ℕ}
    {L : Fin t → Fin 3 → V} {W : Fin b → Fin 5 → V} (hP : Pieces x L W)
    (hg : ∀ j, ∃ g, ∀ k b, j ≠ k → ¬Orth x (L j g) (L k b)) :
    numExtra (orthGraph x) + 2 ≤ 3 * b.choose 2 + 2 * (t * b) + t.choose 2 :=
  (Nat.add_le_add_right (extra_le_between h.isRays hP) 2).trans (between_le h hP hg)

/-! ### 4. Prices -/

/-- **From rays to bases**, any price `N`: `N ≤ 3 k + 1`. -/
theorem bases_of_price {V : Type} {x : V → E} (hx : IsRays x) {N : ℕ} (hN : ZeroNeeds N)
    {F : Finset (Finset V)} (hF : ∀ t ∈ F, (orthGraph x).IsNClique 3 t) {v : V}
    (hf : Forces x F v) : N ≤ 3 * F.card + 1 := by
  have h1 := price_le hx hN hF hf
  have h2 := Finset.card_insert_le v (F.biUnion id)
  have h3 : (F.biUnion id).card ≤ F.card * 3 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun t ht => (hF t ht).card_eq.le
  omega

/-- **Few common rays**: with `k` bases that force a 0, the number of incidences lost by common rays,
`3 k - (number of rays)`, is at most `3 k + 1 - N`: with price 20 at most 2 for seven bases, at most
5 for eight. -/
theorem few_common {V : Type} {x : V → E} (hx : IsRays x) (h20 : ZeroNeeds 20)
    {F : Finset (Finset V)} (hF : ∀ t ∈ F, (orthGraph x).IsNClique 3 t) {v : V}
    (hf : Forces x F v) :
    (F.card = 7 → 3 * F.card ≤ (F.biUnion id).card + 2) ∧
      (F.card = 8 → 3 * F.card ≤ (F.biUnion id).card + 5) := by
  have h1 := price_le hx h20 hF hf
  have h2 := Finset.card_insert_le v (F.biUnion id)
  constructor <;> intro h <;> omega

/-- **A forced 1 has at least the price of a forced 0.** -/
theorem one_needs {N : ℕ} (hN : ZeroNeeds N) {Y : Type} [Fintype Y] {y : Y → E} (hy : IsRays y)
    {v : Y} (hv : ∀ c, IsColouring y Set.univ c → v ∈ c) : N ≤ Fintype.card Y := by
  by_cases h : ∃ u, Orth y v u
  · obtain ⟨u, o⟩ := h
    exact hN Y y u hy fun c hc hu => hc.not_orth v (hv c hc) u hu (hy.ne_of_orth o) o
  · push Not at h
    refine hN Y y v hy fun c hc hvc => ?_
    refine (hv (c \ {v}) ⟨fun _ _ => trivial, fun a ha b hb => hc.not_orth a ha.1 b hb.1,
      fun T hT hT' => ?_⟩).2 rfl
    obtain ⟨i, hi⟩ := hc.meets T hT hT'
    refine ⟨i, hi, fun e => ?_⟩
    have e : T i = v := e
    obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by
      have : ∀ i : Fin 3, ∃ j, i ≠ j := by decide
      exact this i
    exact h (T j) (e ▸ hT i j hj)

end ThreeLoose
