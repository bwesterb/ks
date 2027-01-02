import FifteenOff.Weights

/-! # Fifteen bases off a prescribed ray (math-model 107zm): main theorems

READ THIS.  `first`, `second`, `prescribed15`, `distribution`, `sixteen`, all from the certificate `Overlap` of section 3. -/

open scoped InnerProductSpace
open TriangleRules Finset RotatingSectors DoubleMisses

namespace FifteenOff

/-- **(1).** -/
theorem first (O : Overlap) : First := by
  classical
  intro V _ x hx w w0 u u0
  obtain ⟨μ, m0, m1, h1, h2⟩ := O V x hx u u0
  by_contra no
  push Not at no
  have up : ∀ S : Finset V, 2 * ∑ v ∈ S, w v - ∑ a ∈ S, ∑ b ∈ S, J x w a b < 2 * (871729 / 1000000 * ∑ v, w v * proj u (x v) - 527 / 1000000 * mass x w) := fun S => by
    obtain ⟨I, -, i, le⟩ := prune (x := x) w0 _ S rfl
    have := no I i; linarith
  obtain ⟨R, hR⟩ : ∃ R, R = 871729 / 1000000 * ∑ v, w v * proj u (x v) - 527 / 1000000 * mass x w := ⟨_, rfl⟩
  rw [← hR] at up
  have l1 : ∑ S, μ S * (2 * ∑ v ∈ S, w v - ∑ a ∈ S, ∑ b ∈ S, J x w a b) < 2 * R := by
    have q : ∑ S, μ S * (2 * R) = 2 * R := by rw [← sum_mul, m1, one_mul]
    rw [← q]
    obtain ⟨S, hS⟩ : ∃ S, 0 < μ S := by
      by_contra k; push Not at k
      have := sum_nonpos fun S (_ : S ∈ univ) => k S
      rw [m1] at this; norm_num at this
    exact sum_lt_sum (fun S _ => mul_le_mul_of_nonneg_left (up S).le (m0 S)) ⟨S, mem_univ _, mul_lt_mul_of_pos_left (up S) hS⟩
  have e1 : ∑ S, μ S * ∑ v ∈ S, w v = ∑ v, w v * ∑ S with v ∈ S, μ S := by
    have : ∀ S, μ S * ∑ v ∈ S, w v = ∑ v, if v ∈ S then w v * μ S else 0 := fun S => by rw [sum_ite_mem, univ_inter, mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [sum_congr rfl fun S _ => this S, sum_comm]; exact sum_congr rfl fun v _ => by rw [mul_sum, sum_filter]
  have e2 : ∑ S, μ S * ∑ a ∈ S, ∑ b ∈ S, J x w a b = ∑ a, ∑ b, J x w a b * ∑ S with a ∈ S ∧ b ∈ S, μ S := by
    have : ∀ S, μ S * ∑ a ∈ S, ∑ b ∈ S, J x w a b = ∑ a, ∑ b, if a ∈ S ∧ b ∈ S then J x w a b * μ S else 0 := fun S => by
      have h : ∀ a, (∑ b, if a ∈ S ∧ b ∈ S then J x w a b * μ S else 0) = if a ∈ S then μ S * ∑ b ∈ S, J x w a b else 0 := fun a => by
        by_cases k : a ∈ S
        · simp only [k, true_and, if_true]; rw [sum_ite_mem, univ_inter, mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
        · simp [k]
      rw [sum_congr rfl fun a _ => h a, sum_ite_mem, univ_inter, mul_sum]
    rw [sum_congr rfl fun S _ => this S, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun b _ => by rw [mul_sum, sum_filter]
  have b1 : 871729 / 1000000 * ∑ v, w v * proj u (x v) ≤ ∑ v, w v * ∑ S with v ∈ S, μ S := by
    rw [mul_sum]; exact sum_le_sum fun v _ => by have := mul_le_mul_of_nonneg_left (h1 v) (w0 v); linarith
  have b2 : ∑ a, ∑ b, J x w a b * ∑ S with a ∈ S ∧ b ∈ S, μ S ≤ 527 / 1000000 * ∑ a, ∑ b, J x w a b := by
    rw [mul_sum]; refine sum_le_sum fun a _ => ?_
    rw [mul_sum]; refine sum_le_sum fun b _ => ?_
    by_cases k : a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (h2 a b k.1 k.2) (J_nonneg w0 a b)
    · have : J x w a b = 0 := ite_eq_right k
      rw [this]; simp
  have e3 : ∑ S, μ S * (2 * ∑ v ∈ S, w v - ∑ a ∈ S, ∑ b ∈ S, J x w a b) = 2 * ∑ S, μ S * ∑ v ∈ S, w v - ∑ S, μ S * ∑ a ∈ S, ∑ b ∈ S, J x w a b := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [e3, e1, e2] at l1
  unfold mass at hR; linarith

/-- The projections on some direction add up to at least a third of the weight (the trace). -/
theorem third {V : Type} [Fintype V] {x : V → E} (hx : BowTies.IsRays x) (w : V → ℝ) : ∃ e : E, e ≠ 0 ∧ ∑ v, w v ≤ 3 * ∑ v, w v * proj e (x v) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have one : ∀ v, ∑ i, proj (b i) (x v) = 1 := fun v => by
    have n := norm_ne_zero_iff.2 (hx.1 v)
    have p := b.sum_sq_norm_inner_right (x v)
    simp only [Real.norm_eq_abs, sq_abs] at p
    unfold proj
    have : ∀ i, ⟪b i, x v⟫_ℝ ^ 2 / (‖b i‖ ^ 2 * ‖x v‖ ^ 2) = ⟪b i, x v⟫_ℝ ^ 2 / ‖x v‖ ^ 2 := fun i => by rw [b.norm_eq_one i, one_pow, one_mul]
    rw [sum_congr rfl fun i _ => this i, ← sum_div, p, div_self (pow_ne_zero 2 n)]
  have tot : ∑ i, ∑ v, w v * proj (b i) (x v) = ∑ v, w v := by rw [sum_comm]; exact sum_congr rfl fun v _ => by rw [← mul_sum, one, mul_one]
  by_contra no
  push Not at no
  have h := fun i => no (b i) (b.orthonormal.ne_zero i)
  have a0 := h 0; have a1 := h 1; have a2 := h 2
  rw [Fin.sum_univ_three] at tot; linarith

/-- **(2).** -/
theorem second (O : Overlap) : Second := by
  classical
  intro V _ x hx w w0 u u0
  have gen : ∀ K κ : ℝ, 0 ≤ K → ∑ a, ∑ b, J x w a b ≤ K * ∑ v, w v → κ = 871729 / 1000000 - 527 / 1000000 * (3 * K / 2) → 0 ≤ κ → ∃ I, Indep x I ∧ κ * ∑ v, w v * proj u (x v) ≤ ∑ v ∈ I, w v := fun K κ K0 hK hκ κ0 => by
    obtain ⟨e, e0, he⟩ := third hx w
    have go : ∀ d : E, d ≠ 0 → ∑ v, w v ≤ 3 * ∑ v, w v * proj d (x v) → ∑ v, w v * proj u (x v) ≤ ∑ v, w v * proj d (x v) → ∃ I, Indep x I ∧ κ * ∑ v, w v * proj u (x v) ≤ ∑ v ∈ I, w v := fun d d0 h1 h2 => by
      obtain ⟨I, i, le⟩ := first O V x hx w w0 d d0
      refine ⟨I, i, (mul_le_mul_of_nonneg_left h2 κ0).trans (le_trans ?_ le)⟩
      have := mul_le_mul_of_nonneg_left h1 K0
      rw [hκ]; unfold mass; nlinarith
    rcases le_total (∑ v, w v * proj u (x v)) (∑ v, w v * proj e (x v)) with k | k
    · exact go e e0 he k
    · exact go u u0 (by linarith) le_rfl
  exact ⟨fun h => gen (32 / 5) _ (by norm_num) (levels 50 _ (fun P hP => ord50 hx P hP) _ h w w0 rfl) (by norm_num) (by norm_num),
    fun h => gen 5 _ (by norm_num) (levels 30 _ (fun P hP => ord30 hx P hP) _ h w w0 rfl) (by norm_num) (by norm_num)⟩

/-- **(2) with `u` prescribed**, for weights counted on at most fifty rays `D`. -/
theorem with_u (O : Overlap) {V : Type} [Fintype V] {x : V → E} (hx : BowTies.IsRays x) (u : V) (D : Finset V) (hD : #D ≤ 50) (w : V → ℝ) (w0 : ∀ v, 0 ≤ w v) :
    ∃ S, (u ∈ S ∧ Indep x S) ∧ 8666698 / 10000000 * ∑ v ∈ D, w v * proj (x u) (x v) ≤ ∑ v ∈ S, w v := by
  classical
  let w' : V → ℝ := fun v => if v ∈ D ∧ ⟪x u, x v⟫_ℝ ≠ 0 then w v else 0
  have w0' : ∀ v, 0 ≤ w' v := fun v => by simp only [w']; split_ifs; exacts [w0 v, le_rfl]
  have le' : ∀ v, w' v ≤ w v := fun v => by simp only [w']; split_ifs; exacts [le_rfl, w0 v]
  have nz : ∀ v, w' v ≠ 0 → v ∈ D ∧ ⟪x u, x v⟫_ℝ ≠ 0 := fun v h => by by_contra k; exact h (ite_eq_right k)
  obtain ⟨I, i, le⟩ := (second O V x hx w' w0' (x u) (hx.1 u)).1 ((card_le_card fun v hv => (nz v (mem_filter.1 hv).2.ne').1).trans hD)
  have e : ∑ v, w' v * proj (x u) (x v) = ∑ v ∈ D, w v * proj (x u) (x v) := by
    rw [← univ_inter D, ← sum_ite_mem]
    refine sum_congr rfl fun v _ => ?_
    by_cases a : v ∈ D
    · by_cases b : ⟪x u, x v⟫_ℝ = 0
      · simp [proj, b]
      · simp [w', a, b]
    · simp [w', a]
  rw [e] at le
  refine ⟨insert u (I.filter fun v => w' v ≠ 0), ⟨mem_insert_self _ _, fun a ha b hb n => ?_⟩, le.trans ?_⟩
  · rcases mem_insert.1 ha with e1 | ha <;> rcases mem_insert.1 hb with e2 | hb
    · exact absurd (e1.trans e2.symm) n
    · rw [e1]; exact (nz b (mem_filter.1 hb).2).2
    · rw [e2, real_inner_comm]; exact (nz a (mem_filter.1 ha).2).2
    · exact i a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 n
  · rw [← sum_filter_ne_zero I]
    exact (sum_le_sum fun v _ => le' v).trans (sum_le_sum_of_subset_of_nonneg (subset_insert _ _) fun v _ _ => w0 v)

open Classical in
/-- The slots of a list of bases and their total projection. -/
theorem slots {V : Type} [Fintype V] {x : V → E} (hx : BowTies.IsRays x) {u : E} (u0 : u ≠ 0) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) :
    #(T.biUnion id) ≤ 3 * #T ∧ ∑ v ∈ T.biUnion id, (#{t ∈ T | v ∈ t} : ℝ) * proj u (x v) = #T := by
  refine ⟨(card_biUnion_le_card_mul _ _ 3 fun t ht => (hT t ht).1.le).trans (by rw [mul_comm]), ?_⟩
  have sub : ∑ v ∈ T.biUnion id, (#{t ∈ T | v ∈ t} : ℝ) * proj u (x v) = ∑ v, (#{t ∈ T | v ∈ t} : ℝ) * proj u (x v) := sum_subset (subset_univ _) fun v _ hv => by
    have : #{t ∈ T | v ∈ t} = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun t ht vt => hv (mem_biUnion.2 ⟨t, ht, vt⟩))
    rw [this]; simp
  have : ∀ v, (#{t ∈ T | v ∈ t} : ℝ) * proj u (x v) = ∑ t ∈ T, if v ∈ t then proj u (x v) else 0 := fun v => by
    rw [card_filter]; push_cast; rw [sum_mul]; exact sum_congr rfl fun t _ => by split_ifs <;> simp
  rw [sub, sum_congr rfl fun v _ => this v, sum_comm, card_eq_sum_ones]; push_cast
  refine sum_congr rfl fun t ht => ?_
  rw [← proj_base u0 hx.1 (hT t ht), ← sum_filter]; exact sum_congr (by ext v; simp) fun _ _ => rfl

/-- **The theorem.** -/
theorem prescribed15 (O : Overlap) : Prescribed15 := by
  classical
  intro V _ x hx u T hT t15
  have hT' : ∀ t ∈ ({t ∈ T | u ∉ t} : Finset _), IsB x t := fun t ht => hT t (mem_filter.1 ht).1
  obtain ⟨c, tot⟩ := slots hx (hx.1 u) hT'
  obtain ⟨S, ⟨uS, i⟩, le⟩ := with_u O hx u (({t ∈ T | u ∉ t} : Finset _).biUnion id) (c.trans (by omega)) (fun v => #{t ∈ ({t ∈ T | u ∉ t} : Finset _) | v ∈ t}) fun _ => Nat.cast_nonneg _
  refine ⟨S, uS, i, ?_⟩
  have cl := count_le i hT'
  rw [tot] at le
  have a := card_filter_add_card_filter_not (s := T) fun t => u ∈ t
  have sub : ({t ∈ T | u ∈ t} : Finset _) ∪ ({t ∈ {t ∈ T | u ∉ t} | ∃ v ∈ t, v ∈ S} : Finset _) ⊆ ({t ∈ T | ∃ v ∈ t, v ∈ S} : Finset _) := fun t ht => by
    rcases mem_union.1 ht with k | k
    · obtain ⟨p, q⟩ := mem_filter.1 k; exact mem_filter.2 ⟨p, u, q, uS⟩
    · obtain ⟨p, q⟩ := mem_filter.1 k; exact mem_filter.2 ⟨(mem_filter.1 p).1, q⟩
  have d := card_le_card sub
  rw [card_union_of_disjoint (by rw [disjoint_left]; intro t p q; exact (mem_filter.1 (mem_filter.1 q).1).2 (mem_filter.1 p).2)] at d
  have t15' : (#{t ∈ T | u ∉ t} : ℝ) ≤ 15 := by exact_mod_cast t15
  have fin : (#{t ∈ T | u ∉ t} : ℝ) < #{t ∈ ({t ∈ T | u ∉ t} : Finset _) | ∃ v ∈ t, v ∈ S} + 2 := by linarith
  have : #{t ∈ T | u ∉ t} < #{t ∈ ({t ∈ T | u ∉ t} : Finset _) | ∃ v ∈ t, v ∈ S} + 2 := by exact_mod_cast fin
  omega

open Classical in
/-- **Duality**: if for all weights some member of a family `F` of sets reaches the weighted sum of `p`, a distribution on `F` reaches `p` at every ray. -/
theorem duality {V : Type} [Fintype V] (F : Finset (Finset V)) (p : V → ℝ) (h : ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → ∃ S ∈ F, ∑ v, w v * p v ≤ ∑ v ∈ S, w v) :
    ∃ μ : Finset V → ℝ, (∀ S, 0 ≤ μ S) ∧ ∑ S, μ S = 1 ∧ (∀ S, μ S ≠ 0 → S ∈ F) ∧ ∀ v, p v ≤ ∑ S with v ∈ S, μ S := by
  let ind : Finset V → V → ℝ := fun S v => if v ∈ S then 1 else 0
  let K : Set (V → ℝ) := convexHull ℝ (↑(F.image ind) : Set (V → ℝ))
  let D : Set (V → ℝ) := Set.Ici p
  have hit : (K ∩ D).Nonempty := by
    by_contra no
    obtain ⟨f, a, b, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ _) ((F.image ind).finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (convex_Ici _) isClosed_Ici (Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 no) : Disjoint K D)
    let w : V → ℝ := fun v => f (Pi.single v 1)
    have fw : ∀ y : V → ℝ, f y = ∑ v, w v * y v := fun y => by
      have e : y = ∑ v, y v • (Pi.single v 1 : V → ℝ) := by ext z; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [e, map_sum]
      exact sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have w0 : ∀ v, 0 ≤ w v := fun v => by
      by_contra n
      have n := not_le.1 n
      have m : p + ((f p - b) / (-w v) + 1) • (Pi.single v 1 : V → ℝ) ∈ D := by
        have t : 0 ≤ (f p - b) / (-w v) + 1 := by
          have := h3 p (Set.mem_Ici.2 le_rfl); have := div_nonneg (show 0 ≤ f p - b by linarith) (show 0 ≤ -w v by linarith); linarith
        refine Set.mem_Ici.2 (le_add_of_nonneg_right fun z => ?_)
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        exact mul_nonneg t (by rw [Pi.single_apply]; split_ifs <;> norm_num)
      have := h3 _ m
      rw [map_add, map_smul, smul_eq_mul] at this
      have e : ((f p - b) / (-w v) + 1) * w v = -(f p - b) + w v := by have := n.ne; field_simp
      change b < f p + ((f p - b) / (-w v) + 1) * w v at this
      rw [e] at this; linarith
    obtain ⟨S, hS, le⟩ := h w w0
    have a1 := h1 (ind S) (subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ hS)))
    have a2 := h3 p (Set.mem_Ici.2 le_rfl)
    rw [fw] at a1 a2
    have e1 : ∑ v, w v * ind S v = ∑ v ∈ S, w v := by simp [ind]
    rw [e1] at a1; linarith
  obtain ⟨y, yK, yD⟩ := hit
  have inj : Function.Injective ind := fun S T e => by
    ext v; have := congrFun e v; simp only [ind] at this; by_cases p : v ∈ S <;> by_cases q : v ∈ T <;> simp_all
  obtain ⟨ν, n0, n1, n2⟩ := (Finset.mem_convexHull' (s := F.image ind)).1 yK
  rw [sum_image fun a _ b _ e => inj e] at n1 n2
  refine ⟨fun S => if S ∈ F then ν (ind S) else 0, fun S => ?_, ?_, fun S h => ?_, fun v => ?_⟩
  · dsimp only; split_ifs with k; exacts [n0 _ (mem_image_of_mem _ k), le_rfl]
  · rw [← n1, sum_ite_mem, univ_inter]
  · by_contra k; exact h (ite_eq_right k)
  · refine le_trans (Set.mem_Ici.1 yD v) (le_of_eq ?_)
    rw [← n2, Finset.sum_apply]
    have : ∑ S, (if v ∈ S then (if S ∈ F then ν (ind S) else 0) else 0) = ∑ S, if S ∈ F then (ν (ind S) • ind S) v else 0 := sum_congr rfl fun S _ => by
      simp only [ind, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    exact ((sum_filter _ _).trans (this.trans (by rw [sum_ite_mem, univ_inter]))).symm

/-- **A distribution after prescribing.** -/
theorem distribution (O : Overlap) : Distribution := by
  classical
  intro V _ x hx u D hD
  obtain ⟨μ, m0, m1, m2, m3⟩ := duality ((univ : Finset (Finset V)).filter fun S => u ∈ S ∧ Indep x S) (fun v => if v ∈ D then 8666698 / 10000000 * proj (x u) (x v) else 0) fun w w0 => by
    obtain ⟨S, hS, le⟩ := with_u O hx u D hD w w0
    refine ⟨S, mem_filter.2 ⟨mem_univ _, hS⟩, le_trans (le_of_eq ?_) le⟩
    rw [mul_sum, ← univ_inter D, ← sum_ite_mem]
    exact sum_congr rfl fun v _ => by simp only [univ_inter]; split_ifs <;> ring
  exact ⟨μ, m0, m1, fun S h => (mem_filter.1 (m2 S h)).2, fun v hv => by have := m3 v; rw [ite_eq_left hv] at this; convert this⟩

theorem Pair2.symm {V : Type} {x : V → E} {u : V} {T : Finset (Finset V)} {B C : Finset V} (h : Pair2 x u T B C) : Pair2 x u T C B := ⟨h.1.symm, h.2.imp fun _ q => ⟨q.1, fun t => (q.2 t).trans or_comm⟩⟩

theorem Pair2.mem {V : Type} [Fintype V] {x : V → E} {u : V} {T : Finset (Finset V)} {B C : Finset V} (h : Pair2 x u T B C) : B ∈ T ∧ C ∈ T := by
  obtain ⟨-, S, -, q⟩ := h
  exact ⟨(mem_miss.1 ((q B).2 (Or.inl rfl))).1, (mem_miss.1 ((q C).2 (Or.inr rfl))).1⟩

open Classical in
/-- The price argument of 107zl for the new distribution. -/
theorem prices2 (O : Overlap) {V : Type} [Fintype V] {x : V → E} (hx : BowTies.IsRays x) (u : V) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (t16 : #T ≤ 16) (p : Finset V → ℝ) (p0 : ∀ t, 0 ≤ p t) (c : ℝ)
    (h : ∀ S, u ∈ S → Indep x S → c ≤ ∑ t ∈ miss T S, p t) : c ≤ 1333302 / 10000000 * ∑ t ∈ T, p t := by
  obtain ⟨μ, m0, m1, mc, ml⟩ := distribution O V x hx u (T.biUnion id) ((slots hx (hx.1 u) hT).1.trans (by omega))
  have one : ∀ t ∈ T, ∑ S with t ∈ miss T S, μ S ≤ 1333302 / 10000000 := fun t ht => by
    have hit : ∀ S, μ S * (if t ∈ miss T S then 1 else 0) + ∑ v ∈ t, μ S * (if v ∈ S then 1 else 0) ≤ μ S := fun S => by
      by_cases z : μ S = 0
      · simp [z]
      have co := mc S z
      rw [← mul_sum, ← mul_add]
      refine mul_le_of_le_one_right (m0 S) ?_
      rw [← sum_filter, show (∑ a ∈ t with a ∈ S, (1 : ℝ)) = #{v ∈ t | v ∈ S} by simp]
      have c1 : #{v ∈ t | v ∈ S} ≤ 1 := card_le_one.2 fun a ha b hb => by
        by_contra n
        exact co.2 a (mem_filter.1 ha).2 b (mem_filter.1 hb).2 n ((hT t ht).2 a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 n)
      have c1' : (#{v ∈ t | v ∈ S} : ℝ) ≤ 1 := by exact_mod_cast c1
      split_ifs with k
      · have : #{v ∈ t | v ∈ S} = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv => (mem_miss.1 k).2 v hv)
        rw [this]; norm_num
      · linarith
    have s := sum_le_sum fun S (_ : S ∈ univ) => hit S
    rw [sum_add_distrib, m1, sum_comm] at s
    have e1 : ∑ S, μ S * (if t ∈ miss T S then 1 else 0) = ∑ S with t ∈ miss T S, μ S := by rw [sum_filter]; exact sum_congr rfl fun S _ => by split_ifs <;> simp
    have e2 : ∀ v, ∑ S, μ S * (if v ∈ S then 1 else 0) = ∑ S with v ∈ S, μ S := fun v => by rw [sum_filter]; exact sum_congr rfl fun S _ => by split_ifs <;> simp
    have l : 8666698 / 10000000 * ∑ v ∈ t, proj (x u) (x v) ≤ ∑ v ∈ t, ∑ S, μ S * (if v ∈ S then 1 else 0) := by rw [mul_sum]; exact sum_le_sum fun v hv => by rw [e2]; exact ml v (mem_biUnion.2 ⟨t, ht, hv⟩)
    rw [proj_base (hx.1 u) hx.1 (hT t ht)] at l
    rw [e1] at s; linarith
  calc c = ∑ S, μ S * c := by rw [← sum_mul, m1, one_mul]
    _ ≤ ∑ S, μ S * ∑ t ∈ miss T S, p t := sum_le_sum fun S _ => by
      by_cases z : μ S = 0
      · simp [z]
      · exact mul_le_mul_of_nonneg_left (h S (mc S z).1 (mc S z).2) (m0 S)
    _ = ∑ t ∈ T, p t * ∑ S with t ∈ miss T S, μ S := by
      have : ∀ S, μ S * ∑ t ∈ miss T S, p t = ∑ t ∈ T, p t * (if t ∈ miss T S then μ S else 0) := fun S => by
        rw [mul_sum, show miss T S = T.filter (fun t => t ∈ miss T S) by ext t; rw [mem_filter]; exact ⟨fun k => ⟨(mem_miss.1 k).1, k⟩, fun k => k.2⟩, sum_filter]
        exact sum_congr rfl fun t ht => by
          have : t ∈ T.filter (fun t => t ∈ miss T S) ↔ t ∈ miss T S := by rw [mem_filter]; exact ⟨fun k => k.2, fun k => ⟨ht, k⟩⟩
          simp only [this]; split_ifs <;> ring
      rw [sum_congr rfl fun S _ => this S, sum_comm]
      exact sum_congr rfl fun t _ => by rw [← mul_sum, sum_filter]
    _ ≤ ∑ t ∈ T, p t * (1333302 / 10000000) := sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (one t ht) (p0 t)
    _ = _ := by rw [← sum_mul, mul_comm]

/-- **Sixteen bases off `u`.** -/
theorem sixteen (O : Overlap) : Sixteen := by
  classical
  intro V _ x hx u T hT t16 two
  refine ⟨fun B hB => ?_, ?_⟩
  · -- leave `B` out and apply the theorem
    have c := card_erase_of_mem hB
    obtain ⟨S, uS, i, h⟩ := prescribed15 O V x hx u (T.erase B) (fun t ht => (hT t (mem_of_mem_erase ht)).1) ((card_le_card (filter_subset _ _)).trans (by omega))
    have t2 := two S uS i
    have a := card_filter_add_card_filter_not (s := T.erase B) fun t => ∃ v ∈ t, v ∈ S
    have sub : (miss T S).erase B ⊆ ({t ∈ T.erase B | ¬∃ v ∈ t, v ∈ S} : Finset _) := fun t ht => by
      obtain ⟨n, m⟩ := mem_erase.1 ht
      obtain ⟨m1, m2⟩ := mem_miss.1 m
      exact mem_filter.2 ⟨mem_erase.2 ⟨n, m1⟩, fun ⟨v, h1, h2⟩ => m2 v h1 h2⟩
    have l := card_le_card sub
    have g := pred_card_le_card_erase (s := miss T S) (a := B)
    have Bm : B ∈ miss T S := by by_contra k; rw [erase_eq_of_notMem k] at l; omega
    have g' := card_erase_of_mem Bm
    obtain ⟨C, hC⟩ := card_eq_one.1 (show #((miss T S).erase B) = 1 by omega)
    have CB : C ≠ B := (mem_erase.1 (hC ▸ mem_singleton_self C : C ∈ (miss T S).erase B)).1
    exact ⟨C, CB.symm, S, ⟨uS, i⟩, fun t => by rw [← insert_erase Bm, hC]; simp⟩
  let N : Finset (Finset V) → Finset (Finset V) := fun U => {z | ∃ a ∈ U, Pair2 x u T a z}
  have hN : ∀ U z, z ∈ N U ↔ ∃ a ∈ U, Pair2 x u T a z := fun U z => by simp [N]
  have NT : ∀ U, N U ⊆ T := fun U z hz => by obtain ⟨a, -, q⟩ := (hN U z).1 hz; exact q.mem.2
  have hall : ∀ U ⊆ T, #U ≤ #(N U) + 2 := fun U UT => by
    let p : Finset V → ℝ := fun t => 1 + (1 + (if t ∈ N U then 1 else 0) - (if t ∈ U then 1 else 0)) / 2
    have q0 : ∀ t, 0 ≤ (1 + (if t ∈ N U then (1 : ℝ) else 0) - (if t ∈ U then 1 else 0)) / 2 := fun t => by split_ifs <;> norm_num
    have := prices2 O hx u (fun t ht => (hT t ht).1) t16.le p (fun t => by have := q0 t; simp only [p]; linarith) 3 fun S uS i => by
      have t2 := two S uS i
      have big : (#(miss T S) : ℝ) ≤ ∑ t ∈ miss T S, p t := by
        rw [card_eq_sum_ones]; push_cast; exact sum_le_sum fun t _ => by have := q0 t; simp only [p]; linarith
      rcases Nat.lt_or_ge 2 #(miss T S) with k | k
      · have : (3 : ℝ) ≤ #(miss T S) := by exact_mod_cast k
        linarith
      · obtain ⟨B, D, BD, e⟩ := card_eq_two.1 (le_antisymm k t2)
        have P : Pair2 x u T B D := ⟨BD, S, ⟨uS, i⟩, fun t => by rw [e]; simp⟩
        rw [e, sum_pair BD]
        have h1 : B ∈ U → D ∈ N U := fun h => (hN U D).2 ⟨B, h, P⟩
        have h2 : D ∈ U → B ∈ N U := fun h => (hN U B).2 ⟨D, h, P.symm⟩
        simp only [p]
        by_cases a : B ∈ U <;> by_cases b : D ∈ U
        · simp only [a, b, h1 a, h2 b, if_true]; norm_num
        · simp only [a, b, h1 a, if_true, if_false]; split_ifs <;> norm_num
        · simp only [a, b, h2 b, if_true, if_false]; split_ifs <;> norm_num
        · simp only [a, b, if_false]; split_ifs <;> norm_num
    have s : ∑ t ∈ T, p t = (3 * #T + #(N U) - #U) / 2 := by
      simp only [p]
      rw [sum_add_distrib, ← sum_div, sum_sub_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, inter_eq_right.2 (NT U), inter_eq_right.2 UT]
      simp only [sum_const, nsmul_eq_mul, mul_one]; ring
    rw [s, t16] at this; push_cast at this
    have r : (#U : ℝ) < #(N U) + 3 := by linarith
    have : #U < #(N U) + 3 := by exact_mod_cast r
    omega
  obtain ⟨U, UT, cU, co⟩ := cover_of_hall (R := Pair2 x u T) (fun _ _ h => h.symm) (fun _ h => h.1 rfl) T (fun _ _ h => h.mem) 2 N hN hall
  exact ⟨U, UT, by omega, co⟩

end FifteenOff
